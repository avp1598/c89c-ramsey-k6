module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Ramsey Multiplicity Constant of $K_6$ ($C_{89c}$): Upper Bound Challenge

Defines the Ramsey multiplicity constant $C_{89c}$ of $K_6$ directly from finite 2-colourings of
$K_n$:
$$C_{89c} = \limsup_{n \to \infty} \frac{\min_c k_6(K_n, c)}{\binom{n}{6}}$$
where $k_6(K_n, c)$ counts monochromatic $6$-cliques in an edge $2$-colouring $c$ of $K_n$.

The three theorems below certify:
1. `QuenchCerts.c89c_le_exact`:
   $C_{89c} \le \frac{291642684592835492281149}{6451130939727446197512699904} = 0.7406877629693398\ldots \cdot 2^{-14}$.
2. `QuenchCerts.c89c_le_07406877630_mul_2pow_neg14`:
   $C_{89c} \le 0.7406877630 \cdot 2^{-14}$.
3. `QuenchCerts.c89c_strictly_improves_jac2026_by_1e5`:
   strict improvement over `[Jac2026]` by strictly more than $10^{-5}$ relative margin.
-/

@[expose] public section

namespace QuenchCerts

open Finset BigOperators

/-- Unordered pairs of distinct vertices in `Fin n` (represented as ordered pairs `i < j`). -/
def edgeFinset (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- A 2-coloring of the edges of `K_n` (value on unordered pair `{i, j}` read at `(i, j)` with `i < j`). -/
abbrev EdgeColoring (n : ℕ) := (Fin n × Fin n) → Bool

/-- Predicate that a 6-element vertex subset `s` is monochromatic red (`true`) under `c`. -/
def isMonoRed (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a < b → c (a, b) = true

/-- Predicate that a 6-element vertex subset `s` is monochromatic blue (`false`) under `c`. -/
def isMonoBlue (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a < b → c (a, b) = false

instance instDecidableIsMonoRed (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) :
    Decidable (isMonoRed n c s) := by
  unfold isMonoRed; infer_instance

instance instDecidableIsMonoBlue (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) :
    Decidable (isMonoBlue n c s) := by
  unfold isMonoBlue; infer_instance

/-- Number of monochromatic `K_6` subgraphs in a 2-coloring `c` of `K_n`. -/
def monoK6Count (n : ℕ) (c : EdgeColoring n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard 6).sum fun s =>
    (if isMonoRed n c s then 1 else 0) + (if isMonoBlue n c s then 1 else 0)

/-- Minimum number of monochromatic `K_6` subgraphs over all 2-colorings of `K_n`. -/
noncomputable def minMonoK6 (n : ℕ) : ℕ :=
  sInf (Set.range (monoK6Count n))

/-- The Ramsey multiplicity constant `C_89c` of `K_6`:
    `lim sup_{n → ∞} (min k_6(K_n)) / C(n, 6)`. -/
noncomputable def ramseyMultiplicityK6 : ℝ :=
  Filter.limsup (fun n : ℕ => (minMonoK6 n : ℝ) / (Nat.choose n 6 : ℝ)) Filter.atTop

/-- Main certified exact rational upper bound on `C_89c = ramseyMultiplicityK6`. -/
theorem c89c_le_exact :
    ramseyMultiplicityK6 ≤
      (291642684592835492281149 : ℝ) / 6451130939727446197512699904 := by
  sorry

/-- Rounded decimal upper bound `C_89c ≤ 0.7406877630 · 2^(-14)`. -/
theorem c89c_le_07406877630_mul_2pow_neg14 :
    ramseyMultiplicityK6 ≤ (7406877630 : ℝ) / 10000000000 * (2 : ℝ) ^ (-14 : ℤ) := by
  sorry

/-- Strict improvement over `[Jac2026]` (`4757458776713226325231370030032091 / 105233402846062332139835966609296457728`)
    by strictly more than `10^(-5)` relative margin. -/
theorem c89c_strictly_improves_jac2026_by_1e5 :
    ramseyMultiplicityK6 <
      ((4757458776713226325231370030032091 : ℝ) / 105233402846062332139835966609296457728) *
        (1 - 1 / 100000) := by
  sorry

end QuenchCerts
