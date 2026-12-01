# Certified Upper Bound $C_{89c} \le 0.7406877630 \cdot 2^{-14}$ for the Ramsey Multiplicity of $K_6$

**Author:** Aditya Veer Parmar (`Inductive ML / canonical.ml`, `@avp1598`)  
**License:** Apache-2.0  
**Leaderboard Target:** [`teorth/optimizationproblems` — Constant `89c`](https://teorth.github.io/optimizationproblems/constants/89c.html)

---

## Main Result

We establish an exact rational, formally certified upper bound on the Ramsey multiplicity constant $C_{89c}$ of $K_6$:

$$C_{89c} \le \frac{291642684592835492281149}{6451130939727446197512699904} = 4.52079933452966\ldots \times 10^{-5} = 0.7406877629693398\ldots \cdot 2^{-14} < 0.7406877630 \cdot 2^{-14}.$$

| Metric | Previous Best `[Jac2026]` | This Work (`W89c`) |
| :--- | :--- | :--- |
| Exact rational bound | $\dfrac{4757458776713226325231370030032091}{105233402846062332139835966609296457728}$ | $\dfrac{291642684592835492281149}{6451130939727446197512699904}$ |
| Scaled by $2^{14}$ | $0.7406983190659612\ldots \cdot 2^{-14}$ | **$0.7406877629693398\ldots \cdot 2^{-14}$** |
| Leaderboard upper bound | $0.7406983191 \cdot 2^{-14}$ | **$0.7406877630 \cdot 2^{-14}$** |
| Improvement over `[Jac2026]` | — | **$-1.055610 \times 10^{-5} \cdot 2^{-14}$ ($1.425155 \times 10^{-5}$ relative)** |

This construction refines Jacob (`@Jac0xb`)'s $1024$-block $\mathrm{VO}^-(10,2)$ + $32$-cut Cayley step graphon (`[Jac2026]`, at $p = 1105/1541$) and was discovered by GPU evolutionary search using [`inductiveML/quench` `v2.0.0`](https://github.com/inductiveML/quench) (commit `8db3223955a1b65747d209c7b9a70125d2330d08`, $6.19 \times 10^{10}$ candidate sign lifts on 1$\times$ NVIDIA RTX PRO 6000 Blackwell; witness discovered at $t = 9.4\text{ s}$).

---

## 4-Line Closed-Form Construction (Only 3 Values: $\{0, \frac{49}{113}, 1\}$)

Index $2{,}048$ equal-weight ($1/2048$) graphon blocks by $(u, v, w, a) \in \mathbb{F}_2^3 \times \mathbb{F}_2^4 \times \mathbb{F}_2^3 \times \mathbb{F}_2$. Writing $v = (v_0, v_1, v_2, v_3) \in \mathbb{F}_2^4$ as $v_0 + 2v_1 + 4v_2 + 8v_3 \in \{0,\ldots,15\}$:

1. **Elliptic quadratic form:** $Q_4(v) = (v_0 \lor v_1) \oplus (v_3 \land \neg v_2)$ ($6$ zeros, $10$ ones).
2. **$4$-element bipartite cut:** $F_4 = \{1, 3, 6, 14\} \subset Q_4^{-1}(1)$ (every element crosses the bipartition $v_0 \oplus v_2 = 1$).
3. **Symmetric cocycle phase $\psi_4(v, dv) \in \mathbb{F}_2$ on $dv \in F_4$:**
   $$\psi_4(v, 1) = v_1, \quad \psi_4(v, 3) = 0, \quad \psi_4(v, 6) = v_1 \oplus v_2 \oplus v_3, \quad \psi_4(v, 14) = v_1 \oplus v_2.$$
4. **Edge density $W((u,v,w,a),(u',v',w',a'))$** with $(du, dv, dw, da) = (u\oplus u', v\oplus v', w\oplus w', a\oplus a')$:
   $$W = \begin{cases}
   Q_4(dv) \oplus \langle du, dw \rangle \in \{0, 1\} & \text{if } dw \neq 0, \\
   0 & \text{if } dw = 0 \text{ and } Q_4(dv) = 0, \\
   1 & \text{if } dw = 0,\, Q_4(dv) = 1,\text{ and } dv \notin F_4, \\
   49/113 & \text{if } dw = 0,\, dv \in F_4,\text{ and } da \oplus \psi_4(v, dv) = 1, \\
   1 & \text{if } dw = 0,\, dv \in F_4,\text{ and } da \oplus \psi_4(v, dv) = 0.
   \end{cases}$$

### Why This Breaks the Cayley Barrier

Averaging over the split bit $a \in \mathbb{F}_2$ recovers `[Jac2026]`'s $1024$-block $\mathrm{VO}^-(10,2) + F$ Cayley graphon at $p = 81/113$ with balanced split amplitude $\delta = 32/113$ (via the symplectic isomorphism $U = (15, 51, 195)$, $V_4 = (256, 512, 85, 3)$, $W = (4, 16, 64)$). Because $\psi_4(dv, dv) = 0$ for all $dv \in F_4$, the sign lift is manifestly symmetric while inducing frustrated $-1$ $\mathbb{Z}_2$-holonomy on **all $\binom{4}{2} = 6$ parallelogram $4$-cycles** in $F_4$, making the negative non-degenerate quartic term $A_4^{\text{nondeg}} = -0.0041921634 \cdot 2^{-14}$ strictly outweigh the positive degenerate term $A_4^{\text{deg}} = +0.0025475015 \cdot 2^{-14}$ and driving $\delta$ cleanly to the boundary $\delta = 1 - p = 32/113$ at $p = 81/113$.

### Exact Rational Decomposition

Over the common denominator $D = 113^9 \cdot 2^{31} = 6451130939727446197512699904$:

| Component | Exact Numerator (over $D = 113^9 \cdot 2^{31}$) | Value $\times 2^{14}$ |
| :--- | :---: | :---: |
| Base ($H = \emptyset$, `[Jac2026]` at $p = 81/113$) | `291646848250972314368829` | $0.7406983374524113\ldots$ |
| Delta ($H \neq \emptyset$, frustrated $C_4, C_6, K_{2,4}$ orbits) | `-4163658136822087680` | $-1.057448307142 \times 10^{-5}$ |
| **Exact Total (`Base + Delta`)** | **`291642684592835492281149`** | **$0.7406877629693398\ldots$** |

---

## Independent Verification (Zero Floating-Point Trust)

### 1. Zero-Dependency Pure-Python Exact Verifier (`77` lines, `~1.3 s`)

```bash
python3 -I scripts/verify_89c.py
```

Expected output:
```text
PASS exact=291642684592835492281149/6451130939727446197512699904 = 0.740687762969*2^-14 rel_gain=1.425155e-05
```

### 2. Independent Literal $2048 \times 2048$ C++ Recount (Zero Symplectic/Eulerian Shortcuts)

```bash
g++ -O3 -fopenmp -Wall -Wextra -o /tmp/verify_direct_2048 scripts/verify_direct_2048.cpp
/tmp/verify_direct_2048
```

Materializes the full $2048 \times 2048$ rational weight matrix directly from `[Jac2026]`'s original $\mathbb{F}_2^{10}$ coordinates and sums monochromatic $K_6$ weights in exact 192-bit integer arithmetic across sampled vertices `u0 ∈ {0, 1, 777}`:
```text
u0=   0 (8.78s) | RED=0x0000000000003da5_28ec73d1a4645e7d_5c1274a616200000 | BLUE=0x000000000000374b_6bd1172857a41e1a_a0b5b33846e00000 | SUM=0x00000000000074f0_94bd8af9fc087c97_fcc827de5d000000
u0=   1 (7.49s) | RED=0x0000000000003da5_28ec73d1a4645e7d_5c1274a616200000 | BLUE=0x000000000000374b_6bd1172857a41e1a_a0b5b33846e00000 | SUM=0x00000000000074f0_94bd8af9fc087c97_fcc827de5d000000
u0= 777 (6.99s) | RED=0x0000000000003da5_28ec73d1a4645e7d_5c1274a616200000 | BLUE=0x000000000000374b_6bd1172857a41e1a_a0b5b33846e00000 | SUM=0x00000000000074f0_94bd8af9fc087c97_fcc827de5d000000
PASS exact=291642684592835492281149/6451130939727446197512699904 (all 3 sampled vertices match identically)
```

### 3. End-to-End Lean 4 + Mathlib4 Formal Proof (`v4.35.0`, Palomar Layout)

```bash
lake exe cache get
lake build Challenge Solution
lake env leanchecker --fresh Solution
```

And axiom audit:
```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms QuenchCerts.c89c_le_exact
#print axioms QuenchCerts.c89c_le_07406877630_mul_2pow_neg14
#print axioms QuenchCerts.c89c_strictly_improves_jac2026_by_1e5
EOF
```

Expected output (zero `sorry`, zero `native_decide`, standard axioms only):
```text
'QuenchCerts.c89c_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuenchCerts.c89c_le_07406877630_mul_2pow_neg14' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuenchCerts.c89c_strictly_improves_jac2026_by_1e5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Repository Layout

- `Challenge.lean` — Concise (`< 90` lines), Mathlib-only statement of `ramseyMultiplicityK6` and the three certified theorems (`module` header, Palomar Comparator interface).
- `Solution.lean` — Top-level verified proof module importing `QuenchCerts`.
- `QuenchCerts/` — All 12 formal proof modules (`GraphonDef`, `Witness89c`, `Algebra89c`, `Kernel16`, `BaseGraphsCommon`, `BaseGraphs0`–`BaseGraphs3`, `BaseEval89c`, `DeltaEval89c`, `Constant_89c`).
- `comparator.json` & `formalization.yaml` — Palomar Comparator configuration and `v0.4` formalization metadata.
- `scripts/verify_89c.py` — Standalone 77-line pure Python 3 stdlib exact verifier.
- `scripts/verify_direct_2048.cpp` — Independent literal $2048 \times 2048$ 192-bit exact C++ recount.

---

## AI & Compute Disclosure

The non-Cayley balanced sign-split witness was discovered via GPU evolutionary search using `inductiveML/quench` `v2.0.0` (commit `8db3223955a1b65747d209c7b9a70125d2330d08`, $6.19 \times 10^{10}$ candidate sign lifts on 1$\times$ NVIDIA RTX PRO 6000 Blackwell). The algebraic symplectic/Eulerian reduction, Lean 4 + Mathlib4 formalization, standalone pure-Python verifier, literal $2048 \times 2048$ C++ recount, and documentation were prepared with AI assistance (Antigravity / Google DeepMind) under the direction and review of Aditya Veer Parmar. Every mathematical claim is checked end-to-end by Lean 4's kernel (standard axioms only, zero `sorry`, zero `native_decide`) and corroborated by two independent zero-float exact evaluators.
