module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import QuenchCerts.GraphonDef
public import QuenchCerts.Witness89c
public import QuenchCerts.Algebra89c
public import QuenchCerts.BaseEval89c
public import QuenchCerts.DeltaEval89c

/-
  QuenchCerts/Constant_89c.lean — End-to-end formal Lean 4 + Mathlib4 upper bound certificate
  for the Ramsey multiplicity constant C_89c of K_6:

      C_89c ≤ 291642684592835492281149 / 6451130939727446197512699904
            = 0.7406877629693398... · 2^(-14)
            ≤ 0.7406877630 · 2^(-14),

  strictly improving [Jac2026] (`0.740698319065961... · 2^(-14)`) by > 1.425 × 10^(-5) relative.

  Zero `sorry`, zero `native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only.
-/

@[expose] public section


namespace QuenchCerts

open Finset BigOperators

/-- Split `colorDensityReduced c` cleanly into the `H = ∅` base density and `H ≠ ∅` delta density. -/
private lemma colorDensityReduced_eq_base_add_delta (c : Bool) :
    colorDensityReduced c = baseColorDensity c + deltaColorDensity c := by
  unfold colorDensityReduced baseColorDensity deltaColorDensity baseTermW baseGraphVSum
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  have hmem : (∅ : Finset (Fin 6 × Fin 6)) ∈ (E_eq w).powerset.filter isEuler := by
    simp [Finset.mem_filter, Finset.mem_powerset, isEuler, degOdd]
  rw [← Finset.add_sum_erase _ _ hmem]
  simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty]

/-- Exact monochromatic `K_6` homomorphism density of our 2,048-block witness `W89c`. -/
theorem graphonK6Density_W89c :
    graphonK6Density W89c =
      (291642684592835492281149 : ℚ) / 6451130939727446197512699904 := by
  rw [graphonK6Density_W89c_eq_reduced,
      colorDensityReduced_eq_base_add_delta true,
      colorDensityReduced_eq_base_add_delta false]
  have hrearr :
      (baseColorDensity true + deltaColorDensity true) +
      (baseColorDensity false + deltaColorDensity false) =
      (baseColorDensity true + baseColorDensity false) +
      (deltaColorDensity true + deltaColorDensity false) := by ring
  rw [hrearr, baseColorDensity_sum, deltaColorDensity_sum]
  norm_num

/-- Main certified exact rational upper bound on `C_89c = ramseyMultiplicityK6`. -/
theorem c89c_le_exact :
    ramseyMultiplicityK6 ≤
      (291642684592835492281149 : ℝ) / 6451130939727446197512699904 := by
  have h := ramseyMultiplicityK6_le_of_graphon (by decide : 0 < 2048) W89c W89c_nonneg W89c_le_one
  rw [graphonK6Density_W89c] at h
  push_cast at h
  exact h

/-- Rounded decimal upper bound `C_89c ≤ 0.7406877630 · 2^(-14)`. -/
theorem c89c_le_07406877630_mul_2pow_neg14 :
    ramseyMultiplicityK6 ≤ (7406877630 : ℝ) / 10000000000 * (2 : ℝ) ^ (-14 : ℤ) :=
  le_trans c89c_le_exact (by norm_num)

/-- Strict improvement over `[Jac2026]` (`4757458776713226325231370030032091 / 105233402846062332139835966609296457728`)
    by strictly more than `10^(-5)` relative margin. -/
theorem c89c_strictly_improves_jac2026_by_1e5 :
    ramseyMultiplicityK6 <
      ((4757458776713226325231370030032091 : ℝ) / 105233402846062332139835966609296457728) *
        (1 - 1 / 100000) :=
  lt_of_le_of_lt c89c_le_exact (by norm_num)

end QuenchCerts
