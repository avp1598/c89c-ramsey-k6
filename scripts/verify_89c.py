#!/usr/bin/env python3
"""Zero-dependency stdlib exact verifier for C_89c (K_6 Ramsey multiplicity)."""
from collections import Counter; from fractions import Fraction; from functools import cache
from itertools import combinations_with_replacement as cwr, permutations as perms
from math import factorial as fact, prod
EDGES = [(i, j) for i in range(6) for j in range(i + 1, 6)]
Q4 = [((v & 1) | ((v >> 1) & 1)) ^ (((v >> 3) & 1) & (1 ^ ((v >> 2) & 1))) for v in range(16)]
F4, F4S, W1 = (1, 3, 6, 14), frozenset((1, 3, 6, 14)), [1] * 16
PSI = lambda v, d: ((v >> 1) & 1) if d == 1 else (0 if d == 3 else (((v >> 1) ^ (v >> 2) ^ (v >> 3)) & 1 if d == 6 else ((v >> 1) ^ (v >> 2)) & 1))
WB = [[81 if v in F4S else (113 if Q4[v] else 0) for v in range(16)], [32 if v in F4S else (0 if Q4[v] else 113) for v in range(16)]]
SGN = [[1 if Q4[v] else -1 for v in range(16)], [-1 if Q4[v] else 1 for v in range(16)]]
D4 = [[[(32 if c == 0 else -32) * (1 - 2 * PSI(u, u ^ v)) if (u ^ v) in F4S else 0 for v in range(16)] for u in range(16)] for c in (0, 1)]
def fwht16(a):
    a = list(a)
    for h in (1, 2, 4, 8):
        for i in range(0, 16, 2 * h):
            for j in range(i, i + h): a[j], a[j + h] = a[j] + a[j + h], a[j] - a[j + h]
    return a
def gf2_null(cols):
    basis, piv, out = [], {}, [0]
    for idx, col in enumerate(cols):
        v, m = col, 1 << idx
        while v:
            b = v.bit_length() - 1
            if b in piv: v ^= piv[b][0]; m ^= piv[b][1]
            else: piv[b] = (v, m); break
        else: basis.append(m)
    for bm in basis: out += [x ^ bm for x in out]
    return out
GL3 = [[(a if x & 1 else 0) ^ (b if x & 2 else 0) ^ (c if x & 4 else 0) for x in range(8)] for a in range(1, 8) for b in range(1, 8) for c in range(1, 8) if len({0, a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c}) == 8]
W_ORB = Counter()
for m in cwr(range(8), 5): W_ORB[min(tuple(sorted(L[x] for x in m)) for L in GL3)] += 120 // prod(fact(k) for k in Counter(m).values())
AUT = [[(b0 if v & 1 else 0) ^ ((b0 ^ b1) if v & 2 else 0) ^ ((b0 ^ b1 ^ b2) if v & 4 else 0) ^ ((b2 ^ b3) if v & 8 else 0) for v in range(16)] for b0, b1, b2, b3 in perms(F4)]
assert len(GL3) == 168 and sum(W_ORB.values()) == 32768 and all(len(set(L)) == 16 and all(Q4[L[v]] == Q4[v] and (L[v] in F4S) == (v in F4S) for v in range(16)) for L in AUT)
V2_ORB = Counter(min((L[v1], L[v2]) for L in AUT) for v1 in range(16) for v2 in range(16))
WF = {(c, t): fwht16(W1 if t == 0 else (WB[c] if t == 1 else SGN[c])) for c in (0, 1) for t in (0, 1, 2)}
def edge_mat(c, eq, s, h=0):
    f = [[W1] * 6 for _ in range(6)]
    for k, (i, j) in enumerate(EDGES):
        if not ((h >> k) & 1): f[i][j] = f[j][i] = WB[c] if (eq >> k) & 1 else (SGN[c] if (s >> k) & 1 else W1)
    return f
@cache
def eval_base(c, eq, s):
    f, w45, tot = edge_mat(c, eq, s), WF[(c, 1 if (eq >> 14) & 1 else (2 if (s >> 14) & 1 else 0))], 0
    for (v1, v2), mult in V2_ORB.items():
        p012 = f[0][1][v1] * f[0][2][v2] * f[1][2][v1 ^ v2]
        if p012:
            b4, b5 = [f[0][4][x] * f[1][4][x ^ v1] * f[2][4][x ^ v2] for x in range(16)], [f[0][5][x] * f[1][5][x ^ v1] * f[2][5][x ^ v2] for x in range(16)]
            tot += mult * p012 * (sum((f[0][3][v3] * f[1][3][v3 ^ v1] * f[2][3][v3 ^ v2]) * sum(a * b * w for a, b, w in zip(fwht16([b4[x] * f[3][4][x ^ v3] for x in range(16)]), fwht16([b5[x] * f[3][5][x ^ v3] for x in range(16)]), w45)) for v3 in range(16) if f[0][3][v3] * f[1][3][v3 ^ v1] * f[2][3][v3 ^ v2]) // 16)
    return tot
def eval_delta(c, eq, h, s):
    adj = [{j if i == v else i for k, (i, j) in enumerate(EDGES) if (h >> k) & 1 and v in (i, j)} for v in range(6)]
    vh, f = [v for v in range(6) if adj[v]], edge_mat(c, eq, s, h)
    rest, order, assigns, vm = [v for v in range(6) if v not in vh], [vh[0]], [], [0] * 6
    while len(order) < len(vh): order.append(next(v for v in vh if v not in order and (adj[v] & set(order))))
    def dfs(idx, p):
        if idx == len(order): assigns.append((tuple(vm), p)); return
        u, prevs = order[idx], [q for q in order[:idx] if q in adj[order[idx]]]
        for d in F4:
            val = vm[prevs[0]] ^ d
            if all((val ^ vm[q]) in F4S for q in prevs[1:]):
                dp = p * prod(D4[c][vm[q]][val] if q in adj[u] else f[q][u][vm[q] ^ val] for q in order[:idx])
                if dp: vm[u] = val; dfs(idx + 1, dp)
    for r0 in ([0] if order[0] == 0 else range(16)): vm[order[0]] = r0; dfs(1, 1)
    if not rest: return sum(p for _, p in assigns)
    if rest[0] == 0: return sum(p * f[0][rest[1]][x] * prod(f[v][0][m[v]] * f[v][rest[1]][m[v] ^ x] for v in vh) for m, p in assigns for x in range(16))
    return sum(p * (sum(a * b * w for a, b, w in zip(fwht16([prod(f[v][rest[0]][m[v] ^ x] for v in vh) for x in range(16)]), fwht16([prod(f[v][rest[1]][m[v] ^ x] for v in vh) for x in range(16)]), fwht16(f[rest[0]][rest[1]]))) // 16) for m, p in assigns)
tot = Fraction(0)
for w5, mult in W_ORB.items():
    w, eq_i, nz_i = (0,) + w5, [k for k, (i, j) in enumerate(EDGES) if ((0,) + w5)[i] == ((0,) + w5)[j]], [k for k, (i, j) in enumerate(EDGES) if ((0,) + w5)[i] != ((0,) + w5)[j]]
    eq_m = sum(1 << k for k in eq_i)
    s_list = [sum(1 << nz_i[b] for b in range(len(nz_i)) if (m >> b) & 1) for m in gf2_null([((w[EDGES[k][0]] ^ w[EDGES[k][1]]) << (3 * EDGES[k][0])) | ((w[EDGES[k][0]] ^ w[EDGES[k][1]]) << (3 * EDGES[k][1])) for k in nz_i])]
    h_list = [h for m in gf2_null([(1 << EDGES[k][0]) | (1 << EDGES[k][1]) for k in eq_i]) if m for h in (sum(1 << eq_i[b] for b in range(len(eq_i)) if (m >> b) & 1),) if any(all(((col >> i) ^ (col >> j)) & 1 for k, (i, j) in enumerate(EDGES) if (h >> k) & 1) for col in range(32))]
    tot += Fraction(mult * sum(eval_base(c, eq_m, s) + sum(eval_delta(c, eq_m, h, s) for h in h_list) for c in (0, 1) for s in s_list), (1 << len(nz_i)) * (113 ** len(eq_i)))
exact, want, jac = tot / (8**5 * 16**5), Fraction(291642684592835492281149, 6451130939727446197512699904), Fraction(4757458776713226325231370030032091, 105233402846062332139835966609296457728)
assert exact == want and exact < jac and (jac - exact) / jac > Fraction(1, 100000)
print(f"PASS exact={exact.numerator}/{exact.denominator} = {float(exact * 2**14):.12f}*2^-14 rel_gain={float((jac - exact) / jac):.6e}")
