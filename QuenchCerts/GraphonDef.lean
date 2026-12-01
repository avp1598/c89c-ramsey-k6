module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-
  QuenchCerts/GraphonDef.lean — Exact Mathlib4 definition of the Ramsey multiplicity
  constant C_89c of K_6 and the finite-step-graphon probabilistic averaging theorem.

  Zero `sorry`, zero `native_decide`, standard axioms only.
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

/-- Exact rational homomorphism density of monochromatic `K_6` in a finite `M`-block step graphon `W`. -/
def graphonK6Density {M : ℕ} (W : Fin M → Fin M → ℚ) : ℚ :=
  (∑ u : Fin 6 → Fin M,
      (((edgeFinset 6).prod fun e => W (u e.1) (u e.2)) +
       ((edgeFinset 6).prod fun e => 1 - W (u e.1) (u e.2)))) / (M : ℚ) ^ 6

/-- Product probability weight of coloring `c : edgeFinset n → Bool` under fixed block assignment `f`. -/
private def coloringWeight {M n : ℕ} (W : Fin M → Fin M → ℚ)
    (f : Fin n → Fin M) (c : edgeFinset n → Bool) : ℚ :=
  ∏ e : edgeFinset n, if c e then W (f e.1.1) (f e.1.2) else (1 - W (f e.1.1) (f e.1.2))

private lemma coloringWeight_nonneg {M n : ℕ} (W : Fin M → Fin M → ℚ)
    (hW0 : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x y, W x y ≤ 1)
    (f : Fin n → Fin M) (c : edgeFinset n → Bool) :
    0 ≤ coloringWeight W f c := by
  apply Finset.prod_nonneg
  intro e _
  by_cases hc : c e = true
  · simp [hc, hW0]
  · simp [hc]; linarith [hW1 (f e.1.1) (f e.1.2)]

private lemma sum_coloringWeight {M n : ℕ} (W : Fin M → Fin M → ℚ) (f : Fin n → Fin M) :
    ∑ c : (edgeFinset n → Bool), coloringWeight W f c = 1 := by
  unfold coloringWeight
  have h := (Fintype.prod_sum (fun (e : edgeFinset n) (b : Bool) =>
    if b then W (f e.1.1) (f e.1.2) else (1 - W (f e.1.1) (f e.1.2)))).symm
  rw [h]
  apply Finset.prod_eq_one
  intro e _
  simp

/-- Extend a restricted coloring on `edgeFinset n` to `EdgeColoring n`. -/
private def extendColoring {n : ℕ} (c : edgeFinset n → Bool) : EdgeColoring n :=
  fun p => if h : p ∈ edgeFinset n then c ⟨p, h⟩ else false

private lemma isMonoRed_extend_iff {n : ℕ} (c : edgeFinset n → Bool) (s : Finset (Fin n)) :
    isMonoRed n (extendColoring c) s ↔
      ∀ e : edgeFinset n, e.1.1 ∈ s → e.1.2 ∈ s → c e = true := by
  constructor
  · intro h e h1 h2
    have hlt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
    have := h e.1.1 h1 e.1.2 h2 hlt
    simpa [extendColoring, e.2] using this
  · intro h a ha b hb hab
    have hmem : (a, b) ∈ edgeFinset n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    simpa [extendColoring, hmem] using h ⟨(a, b), hmem⟩ ha hb

private lemma isMonoBlue_extend_iff {n : ℕ} (c : edgeFinset n → Bool) (s : Finset (Fin n)) :
    isMonoBlue n (extendColoring c) s ↔
      ∀ e : edgeFinset n, e.1.1 ∈ s → e.1.2 ∈ s → c e = false := by
  constructor
  · intro h e h1 h2
    have hlt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
    have := h e.1.1 h1 e.1.2 h2 hlt
    simpa [extendColoring, e.2] using this
  · intro h a ha b hb hab
    have hmem : (a, b) ∈ edgeFinset n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    simpa [extendColoring, hmem] using h ⟨(a, b), hmem⟩ ha hb

/-- Exact marginal probability that a fixed subset `s` is monochromatic red under `coloringWeight W f`. -/
private lemma sum_coloringWeight_monoRed {M n : ℕ} (W : Fin M → Fin M → ℚ)
    (f : Fin n → Fin M) (s : Finset (Fin n)) :
    ∑ c : (edgeFinset n → Bool),
        coloringWeight W f c * (if isMonoRed n (extendColoring c) s then (1 : ℚ) else 0) =
      ∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), W (f e.1) (f e.2) := by
  have hterm : ∀ c : (edgeFinset n → Bool),
      coloringWeight W f c * (if isMonoRed n (extendColoring c) s then (1 : ℚ) else 0) =
      ∏ e : edgeFinset n,
        (if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if c e then W (f e.1.1) (f e.1.2) else 0)
         else (if c e then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2))) := by
    intro c
    by_cases hm : isMonoRed n (extendColoring c) s
    · rw [ite_eq_left hm, mul_one]
      unfold coloringWeight
      apply Finset.prod_congr rfl
      intro e _
      by_cases hs : e.1.1 ∈ s ∧ e.1.2 ∈ s
      · have ht : c e = true := (isMonoRed_extend_iff c s).mp hm e hs.1 hs.2
        simp [hs, ht]
      · simp [hs]
    · rw [ite_eq_right hm, mul_zero]
      rw [isMonoRed_extend_iff] at hm
      push Not at hm
      rcases hm with ⟨e0, h1, h2, hne⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e0)
      have hf : c e0 = false := Bool.eq_false_iff.mpr hne
      simp [h1, h2, hf]
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (e : edgeFinset n) (b : Bool) =>
    if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if b then W (f e.1.1) (f e.1.2) else 0)
    else (if b then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2)))).symm
  rw [hps]
  have hfactor : ∀ e : edgeFinset n,
      (∑ b : Bool,
        if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if b then W (f e.1.1) (f e.1.2) else 0)
        else (if b then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2))) =
      if e.1.1 ∈ s ∧ e.1.2 ∈ s then W (f e.1.1) (f e.1.2) else 1 := by
    intro e
    by_cases hs : e.1.1 ∈ s ∧ e.1.2 ∈ s <;> simp [hs]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact ⟨⟨p, hp'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩, rfl⟩
  · intro _ _; rfl

/-- Exact marginal probability that a fixed subset `s` is monochromatic blue under `coloringWeight W f`. -/
private lemma sum_coloringWeight_monoBlue {M n : ℕ} (W : Fin M → Fin M → ℚ)
    (f : Fin n → Fin M) (s : Finset (Fin n)) :
    ∑ c : (edgeFinset n → Bool),
        coloringWeight W f c * (if isMonoBlue n (extendColoring c) s then (1 : ℚ) else 0) =
      ∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), (1 - W (f e.1) (f e.2)) := by
  have hterm : ∀ c : (edgeFinset n → Bool),
      coloringWeight W f c * (if isMonoBlue n (extendColoring c) s then (1 : ℚ) else 0) =
      ∏ e : edgeFinset n,
        (if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if c e then 0 else 1 - W (f e.1.1) (f e.1.2))
         else (if c e then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2))) := by
    intro c
    by_cases hm : isMonoBlue n (extendColoring c) s
    · rw [ite_eq_left hm, mul_one]
      unfold coloringWeight
      apply Finset.prod_congr rfl
      intro e _
      by_cases hs : e.1.1 ∈ s ∧ e.1.2 ∈ s
      · have hf : c e = false := (isMonoBlue_extend_iff c s).mp hm e hs.1 hs.2
        simp [hs, hf]
      · simp [hs]
    · rw [ite_eq_right hm, mul_zero]
      rw [isMonoBlue_extend_iff] at hm
      push Not at hm
      rcases hm with ⟨e0, h1, h2, hne⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e0)
      have ht : c e0 = true := by cases h : c e0 <;> simp_all
      simp [h1, h2, ht]
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (e : edgeFinset n) (b : Bool) =>
    if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if b then 0 else 1 - W (f e.1.1) (f e.1.2))
    else (if b then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2)))).symm
  rw [hps]
  have hfactor : ∀ e : edgeFinset n,
      (∑ b : Bool,
        if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if b then 0 else 1 - W (f e.1.1) (f e.1.2))
        else (if b then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2))) =
      if e.1.1 ∈ s ∧ e.1.2 ∈ s then 1 - W (f e.1.1) (f e.1.2) else 1 := by
    intro e
    by_cases hs : e.1.1 ∈ s ∧ e.1.2 ∈ s <;> simp [hs]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact ⟨⟨p, hp'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩, rfl⟩
  · intro _ _; rfl

/-- Averaging the product over any 6-element subset `s ⊆ Fin n` over all block assignments
    `f : Fin n → Fin M` yields `M^(n - 6)` times the 6-tuple sum of `G`. -/
private lemma sum_assignments_subset_prod {M n : ℕ}
    (G : Fin M → Fin M → ℚ) (s : Finset (Fin n)) (hs : s.card = 6) :
    ∑ f : Fin n → Fin M,
        (∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), G (f e.1) (f e.2)) =
      (M : ℚ) ^ (n - 6) *
        ∑ u : Fin 6 → Fin M, ∏ e ∈ edgeFinset 6, G (u e.1) (u e.2) := by
  let emb : Fin 6 ≃o s := s.orderIsoOfFin hs
  have hprod : ∀ f : Fin n → Fin M,
      (∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), G (f e.1) (f e.2)) =
      ∏ e ∈ edgeFinset 6, G (f (emb e.1).1) (f (emb e.2).1) := by
    intro f
    symm
    refine Finset.prod_bij (fun e _ => ((emb e.1).1, (emb e.2).1)) ?_ ?_ ?_ ?_
    · intro e he
      have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
      have hlt' : (emb e.1).1 < (emb e.2).1 := emb.strictMono hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩,
        (emb e.1).2, (emb e.2).2⟩
    · intro a _ b _ h
      have h1 : emb a.1 = emb b.1 := Subtype.ext (Prod.mk.inj h).1
      have h2 : emb a.2 = emb b.2 := Subtype.ext (Prod.mk.inj h).2
      exact Prod.ext (emb.injective h1) (emb.injective h2)
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp1.1).2
      let i1 := emb.symm ⟨p.1, hp1.2.1⟩
      let i2 := emb.symm ⟨p.2, hp1.2.2⟩
      have hi : i1 < i2 := emb.symm.strictMono hlt
      refine ⟨(i1, i2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
      ext <;> simp [i1, i2]
    · intro _ _; rfl
  simp_rw [hprod]
  let eSplit : (Fin n → Fin M) ≃ (Fin 6 → Fin M) × ({x : Fin n // x ∉ s} → Fin M) :=
    { toFun := fun f => (fun i => f (emb i).1, fun x => f x.1)
      invFun := fun p x => if hx : x ∈ s then p.1 (emb.symm ⟨x, hx⟩) else p.2 ⟨x, hx⟩
      left_inv := fun f => by
        funext x; by_cases hx : x ∈ s <;> simp [hx]
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [(emb i).2]
        · simp [i.2] }
  have heq := Fintype.sum_equiv eSplit
      (fun f => ∏ e ∈ edgeFinset 6, G (f (emb e.1).1) (f (emb e.2).1))
      (fun p => ∏ e ∈ edgeFinset 6, G (p.1 e.1) (p.1 e.2))
      (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  congr 1
  have hcard : Fintype.card ({x : Fin n // x ∉ s} → Fin M) = M ^ (n - 6) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hs, Fintype.card_fin]
  rw [hcard, Nat.cast_pow]

/-- Main Probabilistic Averaging Theorem:
    For ANY finite `M`-block step graphon `W : Fin M → Fin M → ℚ` with values in `[0, 1]`
    (`M > 0`) and ANY `n ≥ 6`, there exists a 2-coloring of `K_n` whose monochromatic `K_6` count
    is at most `C(n, 6) * graphonK6Density W`. -/
theorem exists_coloring_le_graphonK6Density {M : ℕ} (hM : 0 < M)
    (W : Fin M → Fin M → ℚ)
    (hW0 : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x y, W x y ≤ 1)
    (n : ℕ) (hn : 6 ≤ n) :
    ∃ c : EdgeColoring n, (monoK6Count n c : ℚ) ≤ (Nat.choose n 6 : ℚ) * graphonK6Density W := by
  have hMpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hExp :
      ∑ f : Fin n → Fin M, ∑ c : (edgeFinset n → Bool),
          coloringWeight W f c * (monoK6Count n (extendColoring c) : ℚ) =
        (M : ℚ) ^ n * ((Nat.choose n 6 : ℚ) * graphonK6Density W) := by
    have h1 : ∀ f : Fin n → Fin M,
        ∑ c : (edgeFinset n → Bool),
            coloringWeight W f c * (monoK6Count n (extendColoring c) : ℚ) =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
          ((∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), W (f e.1) (f e.2)) +
           (∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), (1 - W (f e.1) (f e.2)))) := by
      intro f
      unfold monoK6Count
      simp_rw [Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
               Finset.mul_sum, mul_add]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_add_distrib, sum_coloringWeight_monoRed, sum_coloringWeight_monoBlue]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
        ∑ f : Fin n → Fin M,
          ((∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), W (f e.1) (f e.2)) +
           (∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), (1 - W (f e.1) (f e.2)))) =
        (M : ℚ) ^ (n - 6) *
          (∑ u : Fin 6 → Fin M,
            (((edgeFinset 6).prod fun e => W (u e.1) (u e.2)) +
             ((edgeFinset 6).prod fun e => 1 - W (u e.1) (u e.2)))) := by
      intro s hs
      have hcard : s.card = 6 := (Finset.mem_powersetCard.mp hs).2
      rw [Finset.sum_add_distrib,
          sum_assignments_subset_prod W s hcard,
          sum_assignments_subset_prod (fun x y => 1 - W x y) s hcard,
          ← mul_add, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    unfold graphonK6Density
    have hpow : (M : ℚ) ^ n = (M : ℚ) ^ (n - 6) * (M : ℚ) ^ 6 := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    have hM6 : (M : ℚ) ^ 6 ≠ 0 := pow_ne_zero 6 (ne_of_gt hMpos)
    rw [hpow]
    field_simp [hM6]
  have hMass :
      ∑ f : Fin n → Fin M, ∑ c : (edgeFinset n → Bool), coloringWeight W f c = (M : ℚ) ^ n := by
    simp_rw [sum_coloringWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
             Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
  by_contra hAll
  push Not at hAll
  have hStrict :
      (M : ℚ) ^ n * ((Nat.choose n 6 : ℚ) * graphonK6Density W) <
      ∑ f : Fin n → Fin M, ∑ c : (edgeFinset n → Bool),
          coloringWeight W f c * (monoK6Count n (extendColoring c) : ℚ) := by
    rw [← hMass, Finset.sum_mul]
    have hsum_gt : ∀ f : Fin n → Fin M,
        (∑ c : (edgeFinset n → Bool), coloringWeight W f c) *
          ((Nat.choose n 6 : ℚ) * graphonK6Density W) <
        ∑ c : (edgeFinset n → Bool),
          coloringWeight W f c * (monoK6Count n (extendColoring c) : ℚ) := by
      intro f
      rw [Finset.sum_mul]
      apply Finset.sum_lt_sum
      · intro c _
        exact mul_le_mul_of_nonneg_left (le_of_lt (hAll (extendColoring c)))
          (coloringWeight_nonneg W hW0 hW1 f c)
      · have hpos_ex : ∃ c : (edgeFinset n → Bool), 0 < coloringWeight W f c := by
          by_contra hno
          push Not at hno
          have hle0 : ∑ c : (edgeFinset n → Bool), coloringWeight W f c ≤ 0 :=
            Finset.sum_nonpos (fun c _ => hno c)
          rw [sum_coloringWeight] at hle0
          norm_num at hle0
        rcases hpos_ex with ⟨c0, hc0⟩
        exact ⟨c0, Finset.mem_univ c0, mul_lt_mul_of_pos_left (hAll (extendColoring c0)) hc0⟩
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    have hne : (Finset.univ : Finset (Fin n → Fin M)).Nonempty := Finset.univ_nonempty
    exact Finset.sum_lt_sum_of_nonempty hne (fun f _ => hsum_gt f)
  linarith

/-- Corollary: `ramseyMultiplicityK6 ≤ graphonK6Density W` in `ℝ`. -/
theorem ramseyMultiplicityK6_le_of_graphon {M : ℕ} (hM : 0 < M)
    (W : Fin M → Fin M → ℚ)
    (hW0 : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x y, W x y ≤ 1) :
    ramseyMultiplicityK6 ≤ (graphonK6Density W : ℝ) := by
  unfold ramseyMultiplicityK6
  apply Filter.limsup_le_of_le
  · refine ⟨0, fun a ha => ?_⟩
    rcases Filter.eventually_atTop.mp (Filter.eventually_map.mp ha) with ⟨N, hN⟩
    have h0 : (0 : ℝ) ≤ (minMonoK6 N : ℝ) / (Nat.choose N 6 : ℝ) := by positivity
    exact le_trans h0 (hN N le_rfl)
  · rw [Filter.eventually_atTop]
    refine ⟨6, fun n hn => ?_⟩
    rcases exists_coloring_le_graphonK6Density hM W hW0 hW1 n hn with ⟨c, hc⟩
    have hmin : minMonoK6 n ≤ monoK6Count n c :=
      Nat.sInf_le ⟨c, rfl⟩
    have hch_pos : (0 : ℝ) < (Nat.choose n 6 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hn)
    have hmin_r : (minMonoK6 n : ℝ) ≤ (monoK6Count n c : ℝ) := Nat.cast_le.mpr hmin
    have hc_r : (monoK6Count n c : ℝ) ≤ (Nat.choose n 6 : ℝ) * (graphonK6Density W : ℝ) := by
      exact_mod_cast hc
    rw [div_le_iff₀ hch_pos]
    linarith

end QuenchCerts
