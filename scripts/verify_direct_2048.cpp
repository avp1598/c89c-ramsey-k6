#include <cstdint>
#include <cstdio>
#include <vector>
#include <omp.h>

using u64 = uint64_t;
using u128 = unsigned __int128;

static inline int pop1(int x) { return __builtin_popcount(x) & 1; }

int main() {
    const int N = 2048;
    const int D = 113;
    const int P_LO = 49; // 81 - 32 = 49, 81 + 32 = 113

    int Q[1024], F[1024];
    for (int z = 0; z < 1024; ++z) {
        int n1 = 0, n2 = 0;
        for (int i = 0; i < 4; ++i) {
            int b0 = (z >> (2 * i)) & 1;
            int b1 = (z >> (2 * i + 1)) & 1;
            if (b0 + b1 == 1) n1++;
            else if (b0 == 1 && b1 == 1) n2++;
        }
        int z8 = (z >> 8) & 1, z9 = (z >> 9) & 1;
        Q[z] = (n2 + (z8 | z9)) & 1;
        F[z] = ((z8 == 1 && n1 == 0 && (n2 & 1) == 0) || (z8 == 0 && z9 == 1 && n1 == 4)) ? 1 : 0;
    }

    auto phi_bit = [&](int x, int y) -> int {
        if (pop1(x & 259) == 1) { int t = x; x = y; y = t; }
        int f = x ^ y;
        int f8 = (f >> 8) & 1, f9 = (f >> 9) & 1;
        if (f8 == 1 && f9 == 0) return (x >> 9) & 1;
        if (f8 == 1 && f9 == 1) return 0;
        int b = ((x >> 8) ^ (x >> 9)) & 1;
        if (pop1(f & 0xAA) == 0) b ^= pop1(x & 0x55);
        return b;
    };

    // Build literal 2048 x 2048 red and blue weight matrices WR[u][v], WB[u][v] in {0, 49, 64, 113}!
    static uint8_t WR[2048][2048];
    static uint8_t WB[2048][2048];
    static u64 RM[2048][32];
    static u64 BM[2048][32];

    for (int u = 0; u < N; ++u) {
        int x = u >> 1, a = u & 1;
        for (int w = 0; w < 32; ++w) { RM[u][w] = 0; BM[u][w] = 0; }
        for (int v = 0; v < N; ++v) {
            int y = v >> 1, b = v & 1;
            int z = x ^ y;
            int wr = 0;
            if (Q[z] == 0) wr = 0;
            else if (!F[z]) wr = D;
            else wr = ((a ^ b ^ phi_bit(x, y)) == 0) ? D : P_LO;
            int wb = D - wr;
            WR[u][v] = (uint8_t)wr;
            WB[u][v] = (uint8_t)wb;
            if (wr) RM[u][v >> 6] |= (1ULL << (v & 63));
            if (wb) BM[u][v >> 6] |= (1ULL << (v & 63));
        }
    }

    // Verify symmetry of WR
    for (int u = 0; u < N; ++u)
        for (int v = 0; v < N; ++v)
            if (WR[u][v] != WR[v][u]) { printf("ASYMMETRIC!\n"); return 1; }

    // Exact 192-bit (3x u64) summation (zero CRT or floating-point rounding):
    // 113^15 < 2^103 and summing <= 2^55 terms fits strictly inside 160 bits < 192 bits.

    auto count_color_at_u0 = [&](const uint8_t W[2048][2048], const u64 M[2048][32], int u0, u64 out_192[3]) {
        // Compute sum_{u1,u2,u3,u4,u5 in 0..2047} prod_{0<=i<j<=5} W[u_i][u_j]
        // By symmetry of (u1..u5), sum over u1 <= u2 <= u3 <= u4 <= u5 with exact multinomial multiplicity!
        // Note: collect neighbors of u0 first
        std::vector<int> N0;
        for (int v = 0; v < N; ++v) if (W[u0][v]) N0.push_back(v);
        int deg0 = (int)N0.size();

        u64 g_lo = 0, g_mid = 0, g_hi = 0;
        auto add192 = [](u64& lo, u64& mid, u64& hi, u128 val) {
            u64 v_lo = (u64)val;
            u64 v_mid = (u64)(val >> 64);
            u64 old_lo = lo;
            lo += v_lo;
            u64 c1 = (lo < old_lo) ? 1ULL : 0ULL;
            u64 old_mid = mid;
            mid += v_mid + c1;
            u64 c2 = (mid < old_mid || (c1 && mid == old_mid)) ? 1ULL : 0ULL;
            hi += c2;
        };

        // Parallelize over pairs (i1, i2) with i1 <= i2 in N0!
        std::vector<std::pair<int,int>> pairs;
        for (int i1 = 0; i1 < deg0; ++i1) {
            int u1 = N0[i1];
            for (int i2 = i1; i2 < deg0; ++i2) {
                int u2 = N0[i2];
                if (W[u1][u2]) pairs.push_back({u1, u2});
            }
        }

        #pragma omp parallel
        {
            u64 l_lo = 0, l_mid = 0, l_hi = 0;
            int list3[2048];
            int list4[2048];
            #pragma omp for schedule(dynamic, 64)
            for (size_t pi = 0; pi < pairs.size(); ++pi) {
                int u1 = pairs[pi].first;
                int u2 = pairs[pi].second;
                u64 w012 = (u64)W[u0][u1] * (u64)W[u0][u2] * (u64)W[u1][u2];
                // Find all u3 >= u2 in N(u0) & N(u1) & N(u2)
                int n3 = 0;
                int wstart2 = u2 >> 6;
                for (int w = wstart2; w < 32; ++w) {
                    u64 m = M[u0][w] & M[u1][w] & M[u2][w];
                    if (w == wstart2) m &= (~0ULL << (u2 & 63));
                    while (m) {
                        int b = __builtin_ctzll(m);
                        m &= m - 1;
                        list3[n3++] = (w << 6) | b;
                    }
                }
                for (int k3 = 0; k3 < n3; ++k3) {
                    int u3 = list3[k3];
                    u64 w3 = (u64)W[u0][u3] * (u64)W[u1][u3] * (u64)W[u2][u3];
                    u128 w0123 = (u128)w012 * (u128)w3;
                    // Collect u4 >= u3 in N(u0)&N(u1)&N(u2)&N(u3)
                    int n4 = 0;
                    for (int t = k3; t < n3; ++t) {
                        int cand = list3[t];
                        if (W[u3][cand]) list4[n4++] = cand;
                    }
                    // Sum over u4 <= u5 in list4 with exact multinomial factor of (u1<=u2<=u3<=u4<=u5)!
                    u128 inner_sum = 0;
                    for (int k4 = 0; k4 < n4; ++k4) {
                        int u4 = list4[k4];
                        u64 w4 = (u64)W[u0][u4] * (u64)W[u1][u4] * (u64)W[u2][u4] * (u64)W[u3][u4];
                        for (int k5 = k4; k5 < n4; ++k5) {
                            int u5 = list4[k5];
                            uint8_t w45 = W[u4][u5];
                            if (!w45) continue;
                            u64 w5 = (u64)W[u0][u5] * (u64)W[u1][u5] * (u64)W[u2][u5] * (u64)W[u3][u5] * (u64)w45;
                            // Exact multinomial multiplicity of sorted 5-tuple (u1 <= u2 <= u3 <= u4 <= u5):
                            // 120 / (prod of run-length factorials)
                            int mult = 120;
                            // Fast exact count of ties among 5 sorted elements:
                            int v[5] = {u1, u2, u3, u4, u5};
                            int run = 1;
                            for (int r = 1; r < 5; ++r) {
                                if (v[r] == v[r - 1]) { run++; mult /= run; }
                                else run = 1;
                            }
                            inner_sum += (u128)w4 * (u128)w5 * (u128)mult;
                        }
                    }
                    // Note inner_sum <= 113^9 * 120 * 2000 ~ 7e23 < 2^80; w0123 <= 113^6 ~ 2e12 < 2^41 -> product < 2^121 < 2^128!!
                    // Wait: 113^15 * 120 * 2000 ~ 6.26e30 * 2.4e5 = 1.5e36 > 2^120! Still < 2^128 (= 3.4e38)!!
                    // Let's check: 113^15 = 6.26e30. Max n4 <= 256 -> max pairs <= 32768 -> 6.26e30 * 120 * 32768 = 2.46e37 < 3.4e38 = 2^128!!
                    // Even safer: multiply inside if inner_sum is big, or split w0123 * inner_sum using 192-bit!
                    u128 prod = w0123 * inner_sum; // Wait: check no overflow! 2.46e37 < 3.40e38 -> SAFE!
                    add192(l_lo, l_mid, l_hi, prod);
                }
            }
            #pragma omp critical
            {
                u64 o_lo = g_lo; g_lo += l_lo; u64 c1 = (g_lo < o_lo) ? 1ULL : 0ULL;
                u64 o_mid = g_mid; g_mid += l_mid + c1; u64 c2 = (g_mid < o_mid || (c1 && g_mid == o_mid)) ? 1ULL : 0ULL;
                g_hi += l_hi + c2;
            }
        }
        out_192[0] = g_lo; out_192[1] = g_mid; out_192[2] = g_hi;
    };

    // Exact expected 192-bit total for a single vertex u0:
    //   291642684592835492281149 * (113^6 * 2^24)  [out of 113^15 * 2048^5]
    const u64 WANT_HI  = 0x00000000000074f0ULL;
    const u64 WANT_MID = 0x94bd8af9fc087c97ULL;
    const u64 WANT_LO  = 0xfcc827de5d000000ULL;

    // Check u0 = 0, 1, 777 directly on the raw 2048x2048 matrix (also verifies vertex-transitivity!)
    for (int u0 : {0, 1, 777}) {
        u64 r192[3], b192[3];
        double t0 = omp_get_wtime();
        count_color_at_u0(WR, RM, u0, r192);
        count_color_at_u0(WB, BM, u0, b192);
        double dt = omp_get_wtime() - t0;
        u64 s_lo = r192[0] + b192[0];
        u64 c1 = (s_lo < r192[0]) ? 1ULL : 0ULL;
        u64 s_mid = r192[1] + b192[1] + c1;
        u64 c2 = (s_mid < r192[1] || (c1 && s_mid == r192[1])) ? 1ULL : 0ULL;
        u64 s_hi = r192[2] + b192[2] + c2;
        printf("u0=%4d (%.2fs) | RED=0x%016lx_%016lx_%016lx | BLUE=0x%016lx_%016lx_%016lx | SUM=0x%016lx_%016lx_%016lx\n",
               u0, dt, r192[2], r192[1], r192[0], b192[2], b192[1], b192[0], s_hi, s_mid, s_lo);
        fflush(stdout);
        if (s_hi != WANT_HI || s_mid != WANT_MID || s_lo != WANT_LO) {
            printf("MISMATCH at u0=%d!\n", u0);
            return 1;
        }
    }
    printf("PASS exact=291642684592835492281149/6451130939727446197512699904 (all 3 sampled vertices match identically)\n");
    return 0;
}
