module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import QuenchCerts.GraphonDef
public import QuenchCerts.Witness89c

/-
  QuenchCerts/Algebra89c.lean — Exact algebraic u-averaging (character orthogonality on F_2^3)
  and a-averaging (bipartite Eulerian subgraph expansion on Bool) for the 2,048-block graphon W89c.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section


namespace QuenchCerts

open Finset BigOperators

/-- Sign function `Bool → ℚ`: `true ↦ -1`, `false ↦ 1`. -/
def sgnQ (b : Bool) : ℚ := if b then -1 else 1

lemma sgnQ_xor (a b : Bool) : sgnQ (xor a b) = sgnQ a * sgnQ b := by
  cases a <;> cases b <;> norm_num [sgnQ]

lemma sgnQ_mul_self (a : Bool) : sgnQ a * sgnQ a = 1 := by
  cases a <;> norm_num [sgnQ]

lemma dot3_xor_left (u1 u2 w : Fin 8) :
    dot3 (xor8 u1 u2) w = xor (dot3 u1 w) (dot3 u2 w) := by
  decide +revert

lemma dot3_xor_right (u w1 w2 : Fin 8) :
    dot3 u (xor8 w1 w2) = xor (dot3 u w1) (dot3 u w2) := by
  decide +revert

lemma dot3_zero_right (u : Fin 8) : dot3 u 0 = false := by
  decide +revert

lemma xor8_assoc (a b c : Fin 8) : xor8 (xor8 a b) c = xor8 a (xor8 b c) := by
  decide +revert

lemma xor8_zero_left (a : Fin 8) : xor8 0 a = a := by
  decide +revert

lemma xor8_self (a : Fin 8) : xor8 a a = 0 := by
  decide +revert

lemma xor16_assoc (a b c : Fin 16) : xor16 (xor16 a b) c = xor16 a (xor16 b c) := by
  decide +revert

lemma xor16_self (a : Fin 16) : xor16 a a = 0 := by
  decide +revert

/-- Character orthogonality on `Fin 8 = F_2^3`. -/
lemma sum_sgnQ_dot3 (ξ : Fin 8) :
    (∑ u : Fin 8, sgnQ (dot3 u ξ)) = if ξ = 0 then 8 else 0 := by
  fin_cases ξ <;> simp [Fin.sum_univ_eight, sgnQ, dot3]

/-- Character orthogonality on `Bool = F_2`. -/
lemma sum_sgnQ_bool (b : Bool) :
    (∑ a : Bool, sgnQ (a && b)) = if b then 0 else 2 := by
  cases b <;> norm_num [sgnQ]

/-- Color-projected graphon weight: `true ↦ W`, `false ↦ 1 - W`. -/
def W89cColor (c : Bool) (x y : V2048) : ℚ :=
  if c then W89cPair x y else 1 - W89cPair x y

/-- Base 16-vertex Cayley weight `Wbase4` (mean over `a, a'` on `w = w'`). -/
def Wbase4 (c : Bool) (dv : Fin 16) : ℚ :=
  if c then
    if !Q4 dv then 0 else if F4 dv then (81 : ℚ) / 113 else 1
  else
    if !Q4 dv then 1 else if F4 dv then (32 : ℚ) / 113 else 0

/-- Balanced-split amplitude on `F4` edges (`±32/113 * sgn(psi4)`). -/
def D4 (c : Bool) (v1 v2 : Fin 16) : ℚ :=
  let dv := xor16 v1 v2
  if F4 dv then
    (if c then (32 : ℚ) / 113 else -((32 : ℚ) / 113)) * sgnQ (psi4 v1 dv)
  else 0

lemma D4_symm (c : Bool) (v1 v2 : Fin 16) : D4 c v1 v2 = D4 c v2 v1 := by
  unfold D4
  dsimp only
  rw [psi4_symm v1 v2, xor16_comm v1 v2]

lemma D4_eq_zero_of_not_F4 (c : Bool) (v1 v2 : Fin 16) (h : F4 (xor16 v1 v2) = false) :
    D4 c v1 v2 = 0 := by
  simp [D4, h]

/-- Exact algebraic decomposition of `W89cColor` on `w ≠ w'` edges. -/
lemma W89cColor_ne (c : Bool) (x y : V2048) (hw : x.2.2.1 ≠ y.2.2.1) :
    W89cColor c x y =
      ((1 : ℚ) + sgnQ (xor c (Q4 (xor16 x.2.1 y.2.1))) *
                 sgnQ (dot3 (xor8 x.1 y.1) (xor8 x.2.2.1 y.2.2.1))) / 2 := by
  have hdw : (xor8 x.2.2.1 y.2.2.1).val ≠ 0 := by
    intro h0
    have heq : xor8 x.2.2.1 y.2.2.1 = 0 := Fin.ext h0
    have : x.2.2.1 = y.2.2.1 := by
      have h1 : ∀ a b : Fin 8, xor8 a b = 0 → a = b := by decide
      exact h1 _ _ heq
    exact hw this
  unfold W89cColor W89cPair
  have hne : ((xor8 x.2.2.1 y.2.2.1).val != 0) = true := by
    simp [hdw]
  dsimp only
  rw [ite_eq_left hne]
  cases c <;> cases Q4 (xor16 x.2.1 y.2.1) <;> cases dot3 (xor8 x.1 y.1) (xor8 x.2.2.1 y.2.2.1) <;>
    norm_num [sgnQ]

/-- Exact algebraic decomposition of `W89cColor` on `w = w'` edges. -/
lemma W89cColor_eq (c : Bool) (x y : V2048) (hw : x.2.2.1 = y.2.2.1) :
    W89cColor c x y =
      Wbase4 c (xor16 x.2.1 y.2.1) + sgnQ (xor x.2.2.2 y.2.2.2) * D4 c x.2.1 y.2.1 := by
  have hdw0 : xor8 x.2.2.1 y.2.2.1 = 0 := by rw [hw, xor8_self]
  unfold W89cColor W89cPair Wbase4 D4
  dsimp only
  rw [hdw0]
  by_cases hQ : Q4 (xor16 x.2.1 y.2.1) = true
  · by_cases hF : F4 (xor16 x.2.1 y.2.1) = true
    · cases c <;> cases x.2.2.2 <;> cases y.2.2.2 <;>
        cases psi4 x.2.1 (xor16 x.2.1 y.2.1) <;>
        simp [hQ, hF, sgnQ] <;> norm_num
    · have hFf : F4 (xor16 x.2.1 y.2.1) = false := Bool.eq_false_iff.mpr hF
      cases c <;> simp [hQ, hFf]
  · have hQf : Q4 (xor16 x.2.1 y.2.1) = false := Bool.eq_false_iff.mpr hQ
    have hFf : F4 (xor16 x.2.1 y.2.1) = false := by
      cases h : F4 (xor16 x.2.1 y.2.1)
      · rfl
      · exfalso; have := F4_implies_Q4 _ h; rw [hQf] at this; exact Bool.false_ne_true this
    cases c <;> simp [hQf, hFf]

-- ============================================================================
-- Partition of edgeFinset 6 into E_eq(w) and E_nz(w), boundary ∂_w(S), and evenDeg(H)
-- ============================================================================

/-- Edges of `K_6` whose endpoints share the same `w ∈ Fin 8`. -/
def E_eq (w : Fin 6 → Fin 8) : Finset (Fin 6 × Fin 6) :=
  (edgeFinset 6).filter fun e => w e.1 = w e.2

/-- Edges of `K_6` whose endpoints have distinct `w ∈ Fin 8`. -/
def E_nz (w : Fin 6 → Fin 8) : Finset (Fin 6 × Fin 6) :=
  (edgeFinset 6).filter fun e => w e.1 ≠ w e.2

instance instCommXor8 : Std.Commutative xor8 := ⟨xor8_comm⟩
instance instAssocXor8 : Std.Associative xor8 := ⟨xor8_assoc⟩
instance instCommBoolXor : Std.Commutative xor := ⟨Bool.xor_comm⟩
instance instAssocBoolXor : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- Commutative-associative `Finset.fold` definition of vertex `w`-boundary `ξ_i(w, S)`. -/
def xiW (w : Fin 6 → Fin 8) (S : Finset (Fin 6 × Fin 6)) (i : Fin 6) : Fin 8 :=
  S.fold xor8 0 (fun e => if e.1 = i ∨ e.2 = i then xor8 (w e.1) (w e.2) else 0)

/-- `isCoker w S`: `∀ i : Fin 6, xiW w S i = 0`. -/
def isCoker (w : Fin 6 → Fin 8) (S : Finset (Fin 6 × Fin 6)) : Prop :=
  ∀ i : Fin 6, xiW w S i = 0

instance instDecidableIsCoker (w : Fin 6 → Fin 8) (S : Finset (Fin 6 × Fin 6)) :
    Decidable (isCoker w S) := by
  unfold isCoker; infer_instance

/-- Vertex degree parity in `H` (`true` = odd degree, `false` = even degree). -/
def degOdd (H : Finset (Fin 6 × Fin 6)) (i : Fin 6) : Bool :=
  H.fold xor false (fun e => decide (e.1 = i ∨ e.2 = i))

/-- `isEuler H`: every vertex has even degree in `H`. -/
def isEuler (H : Finset (Fin 6 × Fin 6)) : Prop :=
  ∀ i : Fin 6, degOdd H i = false

instance instDecidableIsEuler (H : Finset (Fin 6 × Fin 6)) : Decidable (isEuler H) := by
  unfold isEuler; infer_instance

private lemma prod_sgnQ_dot3_eq_vertex_prod (u w : Fin 6 → Fin 8)
    (S : Finset (Fin 6 × Fin 6)) (hS : S ⊆ edgeFinset 6) :
    (∏ e ∈ S, sgnQ (dot3 (xor8 (u e.1) (u e.2)) (xor8 (w e.1) (w e.2)))) =
      ∏ i : Fin 6, sgnQ (dot3 (u i) (xiW w S i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [xiW, dot3_zero_right, sgnQ]
  | @insert e S he ih =>
    have heE : e ∈ edgeFinset 6 := hS (Finset.mem_insert_self e S)
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp heE).2
    have hne : e.1 ≠ e.2 := ne_of_lt hlt
    have hS' : S ⊆ edgeFinset 6 := Finset.Subset.trans (Finset.subset_insert e S) hS
    rw [Finset.prod_insert he, ih hS']
    have hR : (∏ i : Fin 6, sgnQ (dot3 (u i) (xiW w (insert e S) i))) =
        (∏ i : Fin 6, sgnQ (dot3 (u i) (if e.1 = i ∨ e.2 = i then xor8 (w e.1) (w e.2) else 0))) *
        (∏ i : Fin 6, sgnQ (dot3 (u i) (xiW w S i))) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hxi : xiW w (insert e S) i =
          xor8 (if e.1 = i ∨ e.2 = i then xor8 (w e.1) (w e.2) else 0) (xiW w S i) := by
        unfold xiW
        exact Finset.fold_insert he
      rw [hxi, dot3_xor_right, sgnQ_xor]
    rw [hR]
    apply congrArg (· * _)
    have hsplit :
        (∏ i : Fin 6, sgnQ (dot3 (u i) (if e.1 = i ∨ e.2 = i then xor8 (w e.1) (w e.2) else 0))) =
        sgnQ (dot3 (u e.1) (xor8 (w e.1) (w e.2))) *
        sgnQ (dot3 (u e.2) (xor8 (w e.1) (w e.2))) := by
      have hsub : ({e.1, e.2} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_pair hne]; simp
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hno : ¬(e.1 = i ∨ e.2 = i) := by
          rintro (h1 | h2)
          · exact hi.1 h1.symm
          · exact hi.2 h2.symm
        simp [hno, dot3_zero_right, sgnQ]
    rw [hsplit, ← sgnQ_xor, ← dot3_xor_left]

/-- Exact `u`-averaging identity over `Fin 6 → Fin 8`! -/
theorem sum_u_E_nz (c : Bool) (v : Fin 6 → Fin 16) (w : Fin 6 → Fin 8) :
    (∑ u : Fin 6 → Fin 8,
        ∏ e ∈ E_nz w,
          ((1 : ℚ) + sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2)))) *
                     sgnQ (dot3 (xor8 (u e.1) (u e.2)) (xor8 (w e.1) (w e.2)))) / 2) =
      ((8 : ℚ) ^ 6 / (2 : ℚ) ^ (E_nz w).card) *
        ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
          ∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2)))) := by
  have hdiv : ∀ u : Fin 6 → Fin 8,
      (∏ e ∈ E_nz w,
        ((1 : ℚ) + sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2)))) *
                   sgnQ (dot3 (xor8 (u e.1) (u e.2)) (xor8 (w e.1) (w e.2)))) / 2) =
      (1 / (2 : ℚ) ^ (E_nz w).card) *
      ∏ e ∈ E_nz w,
        (sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2)))) *
         sgnQ (dot3 (xor8 (u e.1) (u e.2)) (xor8 (w e.1) (w e.2))) + 1) := by
    intro u
    rw [Finset.prod_div_distrib, Finset.prod_const, div_eq_mul_inv, mul_comm, one_div]
    congr 1
    apply Finset.prod_congr rfl
    intro e _; ring
  simp_rw [hdiv, ← Finset.mul_sum]
  have hexp : ∀ u : Fin 6 → Fin 8,
      (∏ e ∈ E_nz w,
        (sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2)))) *
         sgnQ (dot3 (xor8 (u e.1) (u e.2)) (xor8 (w e.1) (w e.2))) + 1)) =
      ∑ S ∈ (E_nz w).powerset,
        (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
        (∏ e ∈ S, sgnQ (dot3 (xor8 (u e.1) (u e.2)) (xor8 (w e.1) (w e.2)))) := by
    intro u
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ S ∈ (E_nz w).powerset,
      (∑ u : Fin 6 → Fin 8,
        (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
        (∏ e ∈ S, sgnQ (dot3 (xor8 (u e.1) (u e.2)) (xor8 (w e.1) (w e.2))))) =
      if isCoker w S then
        (8 : ℚ) ^ 6 * ∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))
      else 0 := by
    intro S hS
    have hSE : S ⊆ edgeFinset 6 :=
      Finset.Subset.trans (Finset.mem_powerset.mp hS) (Finset.filter_subset _ _)
    rw [← Finset.mul_sum]
    simp_rw [prod_sgnQ_dot3_eq_vertex_prod _ w S hSE]
    have hps := (Fintype.prod_sum (fun (i : Fin 6) (ui : Fin 8) => sgnQ (dot3 ui (xiW w S i)))).symm
    rw [hps]
    simp_rw [sum_sgnQ_dot3]
    by_cases hc : isCoker w S
    · rw [ite_eq_left hc]
      have hprod8 : (∏ i : Fin 6, if xiW w S i = 0 then (8 : ℚ) else 0) = (8 : ℚ) ^ 6 := by
        have : ∀ i : Fin 6, (if xiW w S i = 0 then (8 : ℚ) else 0) = 8 := fun i => ite_eq_left (hc i)
        simp [this]
      rw [hprod8, mul_comm]
    · rw [ite_eq_right hc]
      unfold isCoker at hc
      push Not at hc
      rcases hc with ⟨i0, hi0⟩
      have h0 : (∏ i : Fin 6, if xiW w S i = 0 then (8 : ℚ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hi0)
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]
  ring

private lemma prod_sgnQ_bool_eq_vertex_prod (a : Fin 6 → Bool)
    (H : Finset (Fin 6 × Fin 6)) (hH : H ⊆ edgeFinset 6) :
    (∏ e ∈ H, sgnQ (xor (a e.1) (a e.2))) =
      ∏ i : Fin 6, sgnQ (a i && degOdd H i) := by
  induction H using Finset.induction_on with
  | empty =>
    simp [degOdd, sgnQ]
  | @insert e H he ih =>
    have heE : e ∈ edgeFinset 6 := hH (Finset.mem_insert_self e H)
    have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp heE).2
    have hH' : H ⊆ edgeFinset 6 := Finset.Subset.trans (Finset.subset_insert e H) hH
    rw [Finset.prod_insert he, ih hH']
    have hR : (∏ i : Fin 6, sgnQ (a i && degOdd (insert e H) i)) =
        (∏ i : Fin 6, sgnQ (a i && decide (e.1 = i ∨ e.2 = i))) *
        (∏ i : Fin 6, sgnQ (a i && degOdd H i)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hdeg : degOdd (insert e H) i = xor (decide (e.1 = i ∨ e.2 = i)) (degOdd H i) := by
        unfold degOdd
        exact Finset.fold_insert he
      have hand :
          (a i && xor (decide (e.1 = i ∨ e.2 = i)) (degOdd H i)) =
          xor (a i && decide (e.1 = i ∨ e.2 = i)) (a i && degOdd H i) := by
        cases a i <;> cases decide (e.1 = i ∨ e.2 = i) <;> cases degOdd H i <;> rfl
      rw [hdeg, hand, sgnQ_xor]
    rw [hR]
    apply congrArg (· * _)
    have hsub : ({e.1, e.2} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_pair hne]; simp [sgnQ_xor]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hno : ¬(e.1 = i ∨ e.2 = i) := by
        rintro (h1 | h2)
        · exact hi.1 h1.symm
        · exact hi.2 h2.symm
      simp [hno, sgnQ]

/-- Exact `a`-averaging Eulerian subgraph identity over `Fin 6 → Bool`! -/
theorem sum_a_E_eq (c : Bool) (v : Fin 6 → Fin 16) (w : Fin 6 → Fin 8) :
    (∑ a : Fin 6 → Bool,
        ∏ e ∈ E_eq w,
          (Wbase4 c (xor16 (v e.1) (v e.2)) +
           sgnQ (xor (a e.1) (a e.2)) * D4 c (v e.1) (v e.2))) =
      (2 : ℚ) ^ 6 *
        ∑ H ∈ (E_eq w).powerset.filter isEuler,
          (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2))) := by
  have hexp : ∀ a : Fin 6 → Bool,
      (∏ e ∈ E_eq w,
        (Wbase4 c (xor16 (v e.1) (v e.2)) +
         sgnQ (xor (a e.1) (a e.2)) * D4 c (v e.1) (v e.2))) =
      ∑ H ∈ (E_eq w).powerset,
        ((∏ e ∈ H, D4 c (v e.1) (v e.2)) *
         (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))) *
        (∏ e ∈ H, sgnQ (xor (a e.1) (a e.2))) := by
    intro a
    have hcomm : (∏ e ∈ E_eq w,
        (Wbase4 c (xor16 (v e.1) (v e.2)) +
         sgnQ (xor (a e.1) (a e.2)) * D4 c (v e.1) (v e.2))) =
      ∏ e ∈ E_eq w,
        (sgnQ (xor (a e.1) (a e.2)) * D4 c (v e.1) (v e.2) +
         Wbase4 c (xor16 (v e.1) (v e.2))) :=
      Finset.prod_congr rfl (fun e _ => add_comm _ _)
    rw [hcomm, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro H _
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ H ∈ (E_eq w).powerset,
      (∑ a : Fin 6 → Bool,
        ((∏ e ∈ H, D4 c (v e.1) (v e.2)) *
         (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))) *
        (∏ e ∈ H, sgnQ (xor (a e.1) (a e.2)))) =
      if isEuler H then
        (2 : ℚ) ^ 6 *
          ((∏ e ∈ H, D4 c (v e.1) (v e.2)) *
           (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2))))
      else 0 := by
    intro H hH
    have hHE : H ⊆ edgeFinset 6 :=
      Finset.Subset.trans (Finset.mem_powerset.mp hH) (Finset.filter_subset _ _)
    rw [← Finset.mul_sum]
    simp_rw [prod_sgnQ_bool_eq_vertex_prod _ H hHE]
    have hps := (Fintype.prod_sum (fun (i : Fin 6) (ai : Bool) => sgnQ (ai && degOdd H i))).symm
    rw [hps]
    simp_rw [sum_sgnQ_bool]
    by_cases he : isEuler H
    · rw [ite_eq_left he]
      have hprod2 : (∏ i : Fin 6, if degOdd H i then (0 : ℚ) else 2) = (2 : ℚ) ^ 6 := by
        have : ∀ i : Fin 6, (if degOdd H i then (0 : ℚ) else 2) = 2 := fun i => by simp [he i]
        simp [this]
      rw [hprod2, mul_comm]
    · rw [ite_eq_right he]
      unfold isEuler at he
      push Not at he
      rcases he with ⟨i0, hi0⟩
      have ht : degOdd H i0 = true := by cases h : degOdd H i0 <;> simp_all
      have h0 : (∏ i : Fin 6, if degOdd H i then (0 : ℚ) else 2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [ht])
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]

/-- Master Exact Collapse Theorem:
    `graphonK6Density W89c` equals the exact sum over `(w, v, S, H)` after eliminating `u` and `a`! -/
def colorDensityReduced (c : Bool) : ℚ :=
  (∑ w : Fin 6 → Fin 8,
    (1 / (2 : ℚ) ^ (E_nz w).card) *
    ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
      ∑ H ∈ (E_eq w).powerset.filter isEuler,
        ∑ v : Fin 6 → Fin 16,
          (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
          (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))) / ((8 : ℚ) ^ 6 * (16 : ℚ) ^ 6)

theorem graphonK6Density_W89c_eq_reduced :
    graphonK6Density W89c = colorDensityReduced true + colorDensityReduced false := by
  unfold graphonK6Density
  rw [Finset.sum_add_distrib, add_div]
  have hcol : ∀ c : Bool,
      (∑ f : Fin 6 → Fin 2048,
        ∏ e ∈ edgeFinset 6, if c then W89c (f e.1) (f e.2) else 1 - W89c (f e.1) (f e.2)) /
          (2048 : ℚ) ^ 6 = colorDensityReduced c := by
    intro c
    -- Reindex Fin 6 → Fin 2048 via (Fin 6 → Fin 8) × (Fin 6 → Fin 16) × (Fin 6 → Fin 8) × (Fin 6 → Bool)
    let eV : (Fin 6 → Fin 2048) ≃
        ((Fin 6 → Fin 8) × (Fin 6 → Fin 16)) × ((Fin 6 → Fin 8) × (Fin 6 → Bool)) :=
      { toFun := fun f =>
          ((fun i => (idxEquiv (f i)).2.2.1, fun i => (idxEquiv (f i)).2.1),
           (fun i => (idxEquiv (f i)).1, fun i => (idxEquiv (f i)).2.2.2))
        invFun := fun p i => idxEquiv.symm (p.2.1 i, p.1.2 i, p.1.1 i, p.2.2 i)
        left_inv := fun f => by
          funext i
          simp
        right_inv := fun ⟨⟨w, v⟩, ⟨u, a⟩⟩ => by
          ext i <;> simp }
    have hrew := Fintype.sum_equiv eV
      (fun f => ∏ e ∈ edgeFinset 6, if c then W89c (f e.1) (f e.2) else 1 - W89c (f e.1) (f e.2))
      (fun p => ∏ e ∈ edgeFinset 6,
        W89cColor c (p.2.1 e.1, p.1.2 e.1, p.1.1 e.1, p.2.2 e.1)
                    (p.2.1 e.2, p.1.2 e.2, p.1.1 e.2, p.2.2 e.2))
      (fun f => by
        apply Finset.prod_congr rfl
        intro e _
        unfold W89c W89cColor; cases c <;> rfl)
    rw [hrew, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsplit_wv : ∀ (w : Fin 6 → Fin 8) (v : Fin 6 → Fin 16),
        (∑ u : Fin 6 → Fin 8, ∑ a : Fin 6 → Bool,
          ∏ e ∈ edgeFinset 6, W89cColor c (u e.1, v e.1, w e.1, a e.1) (u e.2, v e.2, w e.2, a e.2)) =
        ((8 : ℚ) ^ 6 * (2 : ℚ) ^ 6) *
          ((1 / (2 : ℚ) ^ (E_nz w).card) *
           ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
             ∑ H ∈ (E_eq w).powerset.filter isEuler,
               (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
               (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
               (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))) := by
      intro w v
      have hpart : ∀ (u : Fin 6 → Fin 8) (a : Fin 6 → Bool),
          (∏ e ∈ edgeFinset 6, W89cColor c (u e.1, v e.1, w e.1, a e.1) (u e.2, v e.2, w e.2, a e.2)) =
          (∏ e ∈ E_nz w,
            ((1 : ℚ) + sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2)))) *
                       sgnQ (dot3 (xor8 (u e.1) (u e.2)) (xor8 (w e.1) (w e.2)))) / 2) *
          (∏ e ∈ E_eq w,
            (Wbase4 c (xor16 (v e.1) (v e.2)) +
             sgnQ (xor (a e.1) (a e.2)) * D4 c (v e.1) (v e.2))) := by
        intro u a
        have hunion : edgeFinset 6 = E_nz w ∪ E_eq w := by
          ext e
          simp only [E_nz, E_eq, Finset.mem_union, Finset.mem_filter]
          by_cases h : w e.1 = w e.2
          · simp [h]
          · simp [h]
        have hdisj : Disjoint (E_nz w) (E_eq w) := by
          unfold E_nz E_eq
          rw [Finset.disjoint_filter]
          intro e _ h1 h2; exact h1 h2
        rw [hunion, Finset.prod_union hdisj]
        refine congrArg₂ (· * ·) ?_ ?_
        · apply Finset.prod_congr rfl
          intro e he
          exact W89cColor_ne c _ _ (Finset.mem_filter.mp he).2
        · apply Finset.prod_congr rfl
          intro e he
          exact W89cColor_eq c _ _ (Finset.mem_filter.mp he).2
      simp_rw [hpart, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_u_E_nz c v w, sum_a_E_eq c v w]
      have hmul :
          (((8 : ℚ) ^ 6 / (2 : ℚ) ^ (E_nz w).card) *
             ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
               ∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
          ((2 : ℚ) ^ 6 *
             ∑ H ∈ (E_eq w).powerset.filter isEuler,
               (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
               (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))) =
          ((8 : ℚ) ^ 6 * (2 : ℚ) ^ 6) *
            ((1 / (2 : ℚ) ^ (E_nz w).card) *
             ((∑ S ∈ (E_nz w).powerset.filter (isCoker w),
                ∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
              (∑ H ∈ (E_eq w).powerset.filter isEuler,
                (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
                (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))))) := by ring
      rw [hmul, Finset.sum_mul]
      apply congrArg (((8 : ℚ) ^ 6 * (2 : ℚ) ^ 6) * ·)
      apply congrArg ((1 / (2 : ℚ) ^ (E_nz w).card) * ·)
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro H _
      ring
    simp_rw [hsplit_wv, ← Finset.mul_sum]
    have hswap : ∀ w : Fin 6 → Fin 8,
        (∑ v : Fin 6 → Fin 16,
          ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
            ∑ H ∈ (E_eq w).powerset.filter isEuler,
              (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
              (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
              (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))) =
        ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
          ∑ H ∈ (E_eq w).powerset.filter isEuler,
            ∑ v : Fin 6 → Fin 16,
              (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
              (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
              (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2))) := by
      intro w
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_comm]
    have houter :
        (∑ w : Fin 6 → Fin 8,
          (1 / (2 : ℚ) ^ (E_nz w).card) *
          ∑ v : Fin 6 → Fin 16,
            ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
              ∑ H ∈ (E_eq w).powerset.filter isEuler,
                (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
                (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
                (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))) =
        ∑ w : Fin 6 → Fin 8,
          (1 / (2 : ℚ) ^ (E_nz w).card) *
          ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
            ∑ H ∈ (E_eq w).powerset.filter isEuler,
              ∑ v : Fin 6 → Fin 16,
                (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
                (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
                (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2))) :=
      Finset.sum_congr rfl (fun w _ => congrArg _ (hswap w))
    rw [houter]
    unfold colorDensityReduced
    have h2048 : (2048 : ℚ) ^ 6 = ((8 : ℚ) ^ 6 * (2 : ℚ) ^ 6) * ((8 : ℚ) ^ 6 * (16 : ℚ) ^ 6) := by
      norm_num
    rw [h2048]
    field_simp
  have ht := hcol true
  have hf := hcol false
  simp only [↓reduceIte] at ht
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  push_cast
  rw [ht, hf]

end QuenchCerts
