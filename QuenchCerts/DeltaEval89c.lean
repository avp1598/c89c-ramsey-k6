module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import QuenchCerts.GraphonDef
public import QuenchCerts.Witness89c
public import QuenchCerts.Algebra89c
public import QuenchCerts.Kernel16
public import QuenchCerts.BaseGraphsCommon

/-
  QuenchCerts/DeltaEval89c.lean — Exact evaluation of the balanced-split perturbation
  `deltaColorDensity true + deltaColorDensity false = -4163658136822087680 / 6451130939727446197512699904`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section


namespace QuenchCerts

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Finset BigOperators

-- ============================================================================
-- 1. Delta Color Density and S_6 Invariance of `deltaTerm`
-- ============================================================================

/-- Non-empty Eulerian (`H ≠ ∅`) delta color density component of `colorDensityReduced c`. -/
def deltaColorDensity (c : Bool) : ℚ :=
  (∑ w : Fin 6 → Fin 8,
    (1 / (2 : ℚ) ^ (E_nz w).card) *
    ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
      ∑ H ∈ ((E_eq w).powerset.filter isEuler).erase ∅,
        ∑ v : Fin 6 → Fin 16,
          (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
          (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))) / ((8 : ℚ) ^ 6 * (16 : ℚ) ^ 6)

/-- Total contribution of a fixed subgraph `H ⊆ edgeFinset 6` summed over `(w, S, v)`. -/
def deltaTerm (c : Bool) (H : Finset (Fin 6 × Fin 6)) : ℚ :=
  ∑ w : Fin 6 → Fin 8,
    if H ⊆ E_eq w then
      (1 / (2 : ℚ) ^ (E_nz w).card) *
      ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
        ∑ v : Fin 6 → Fin 16,
          (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
          (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))
    else 0

/-- Bipartiteness predicate on edge finsets of `K_6`. -/
def isBip (H : Finset (Fin 6 × Fin 6)) : Prop :=
  ∃ s : Fin 6 → Bool, ∀ e ∈ H, s e.1 ≠ s e.2

lemma prod_D4_eq_zero_of_not_isBip (c : Bool) (H : Finset (Fin 6 × Fin 6))
    (hNotBip : ¬ isBip H) (v : Fin 6 → Fin 16) :
    (∏ e ∈ H, D4 c (v e.1) (v e.2)) = 0 := by
  by_contra hne
  have hall : ∀ e ∈ H, F4 (xor16 (v e.1) (v e.2)) = true := by
    intro e he
    cases hF : F4 (xor16 (v e.1) (v e.2))
    · exfalso
      exact hne (Finset.prod_eq_zero he (D4_eq_zero_of_not_F4 c (v e.1) (v e.2) hF))
    · rfl
  apply hNotBip
  refine ⟨fun i => side4 (v i), fun e he => ?_⟩
  have hs := F4_implies_side4 _ (hall e he)
  rw [side4_xor] at hs
  intro heq
  dsimp only at heq
  rw [heq, Bool.xor_self] at hs
  exact Bool.false_ne_true hs

/-- Exact `S_6` invariance of `deltaTerm c H`. -/
theorem deltaTerm_perm (c : Bool) (σ : Equiv.Perm (Fin 6))
    {H : Finset (Fin 6 × Fin 6)} (hH : H ⊆ edgeFinset 6) :
    deltaTerm c (permEdges σ H) = deltaTerm c H := by
  unfold deltaTerm
  let eW : (Fin 6 → Fin 8) ≃ (Fin 6 → Fin 8) := Equiv.arrowCongr σ (Equiv.refl _)
  symm
  refine Fintype.sum_equiv eW _ _ (fun w => ?_)
  have hw : eW w = w ∘ σ.symm := rfl
  have hEnzSub : E_nz w ⊆ edgeFinset 6 := Finset.filter_subset _ _
  have hEqSub : E_eq w ⊆ edgeFinset 6 := Finset.filter_subset _ _
  rw [hw, ← permEdges_E_eq σ w, ← permEdges_E_nz σ w, permEdges_card σ hEnzSub]
  have hsubIff : H ⊆ E_eq w ↔ permEdges σ H ⊆ permEdges σ (E_eq w) := by
    constructor
    · exact Finset.image_subset_image
    · intro h
      rw [← permEdges_inv σ hH, ← permEdges_inv σ hEqSub]
      exact Finset.image_subset_image h
  by_cases hsub : H ⊆ E_eq w
  · rw [ite_eq_left hsub, ite_eq_left (hsubIff.mp hsub)]
    congr 1
    refine Finset.sum_nbij (fun S => permEdges σ S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      have hSE : S ⊆ edgeFinset 6 := Finset.Subset.trans hS.1 (Finset.filter_subset _ _)
      exact ⟨Finset.image_subset_image hS.1, (isCoker_permEdges σ w hSE).mpr hS.2⟩
    · intro S1 hS1 S2 hS2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS1 hS2
      have h1 : S1 ⊆ edgeFinset 6 := Finset.Subset.trans hS1.1 (Finset.filter_subset _ _)
      have h2 : S2 ⊆ edgeFinset 6 := Finset.Subset.trans hS2.1 (Finset.filter_subset _ _)
      have := congrArg (permEdges σ.symm) heq
      rwa [permEdges_inv σ h1, permEdges_inv σ h2] at this
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
      have hTE : T ⊆ edgeFinset 6 := Finset.Subset.trans hT.1 (permEdges_subset_edgeFinset σ hEnzSub)
      refine ⟨permEdges σ.symm T, ?_, by simpa using permEdges_inv σ.symm hTE⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      have hs : permEdges σ.symm T ⊆ E_nz w := by
        rw [← permEdges_inv σ hEnzSub]
        exact Finset.image_subset_image hT.1
      have hsE : permEdges σ.symm T ⊆ edgeFinset 6 := Finset.Subset.trans hs hEnzSub
      have hTinv : permEdges σ (permEdges σ.symm T) = T := by simpa using permEdges_inv σ.symm hTE
      exact ⟨hs, (isCoker_permEdges σ w hsE).mp (by rw [hTinv]; exact hT.2)⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hSE : S ⊆ edgeFinset 6 := Finset.Subset.trans hS.1 hEnzSub
      have hEqE : E_eq w ⊆ edgeFinset 6 := Finset.filter_subset _ _
      rw [← permEdges_sdiff σ hEqE hH]
      exact (sum_v_permEdges c σ hSE hH (Finset.Subset.trans Finset.sdiff_subset hEqE)).symm
  · rw [ite_eq_right hsub, ite_eq_right (mt hsubIff.mpr hsub)]

-- ============================================================================
-- 2. Classification of ALL 120 Nonempty Bipartite Eulerian Subgraphs of K_6
-- ============================================================================

def canonC4Mask : Nat := 549
def canonC6Mask : Nat := 21041
def canonK24Mask : Nat := 510

def canonC4 : Finset (Fin 6 × Fin 6) := maskToEdges canonC4Mask
def canonC6 : Finset (Fin 6 × Fin 6) := maskToEdges canonC6Mask
def canonK24 : Finset (Fin 6 × Fin 6) := maskToEdges canonK24Mask

abbrev Perm6Tuple := Nat × Nat × Nat × Nat × Nat × Nat

def perm6Apply (t : Perm6Tuple) (i : Fin 6) : Fin 6 :=
  let (a, b, c, d, e, f) := t
  let v := match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
  ⟨v % 6, Nat.mod_lt _ (by decide)⟩

def perm6Inv (t : Perm6Tuple) (y : Fin 6) : Fin 6 :=
  match (List.finRange 6).find? (fun x => perm6Apply t x == y) with
  | some x => x
  | none => 0

def bipC4List : List (Nat × Perm6Tuple) := [(102, (0, 2, 1, 3, 4, 5)), (170, (0, 2, 1, 4, 3, 5)), (204, (0, 3, 1, 4, 2, 5)), (306, (0, 2, 1, 5, 3, 4)), (340, (0, 3, 1, 5, 2, 4)), (408, (0, 4, 1, 5, 2, 3)), (549, (0, 1, 2, 3, 4, 5)), (579, (0, 1, 3, 2, 4, 5)), (1065, (0, 1, 2, 4, 3, 5)), (1155, (0, 1, 4, 2, 3, 5)), (1548, (0, 3, 2, 4, 1, 5)), (1728, (1, 3, 2, 4, 0, 5)), (2097, (0, 1, 2, 5, 3, 4)), (2307, (0, 1, 5, 2, 3, 4)), (2580, (0, 3, 2, 5, 1, 4)), (2880, (1, 3, 2, 5, 0, 4)), (3096, (0, 4, 2, 5, 1, 3)), (3456, (1, 4, 2, 5, 0, 3)), (4169, (0, 1, 3, 4, 2, 5)), (4229, (0, 1, 4, 3, 2, 5)), (4618, (0, 2, 3, 4, 1, 5)), (4768, (1, 2, 3, 4, 0, 5)), (5126, (0, 2, 4, 3, 1, 5)), (5216, (1, 2, 4, 3, 0, 5)), (8273, (0, 1, 3, 5, 2, 4)), (8453, (0, 1, 5, 3, 2, 4)), (8722, (0, 2, 3, 5, 1, 4)), (8992, (1, 2, 3, 5, 0, 4)), (10246, (0, 2, 5, 3, 1, 4)), (10336, (1, 2, 5, 3, 0, 4)), (12312, (0, 4, 3, 5, 1, 2)), (12672, (1, 4, 3, 5, 0, 2)), (15360, (2, 4, 3, 5, 0, 1)), (16529, (0, 1, 4, 5, 2, 3)), (16649, (0, 1, 5, 4, 2, 3)), (17426, (0, 2, 4, 5, 1, 3)), (17696, (1, 2, 4, 5, 0, 3)), (18442, (0, 2, 5, 4, 1, 3)), (18592, (1, 2, 5, 4, 0, 3)), (20500, (0, 3, 4, 5, 1, 2)), (20800, (1, 3, 4, 5, 0, 2)), (23040, (2, 3, 4, 5, 0, 1)), (24588, (0, 3, 5, 4, 1, 2)), (24768, (1, 3, 5, 4, 0, 2)), (26112, (2, 3, 5, 4, 0, 1))]
def bipC6List : List (Nat × Perm6Tuple) := [(1880, (0, 4, 2, 3, 1, 5)), (1940, (0, 3, 2, 4, 1, 5)), (2776, (0, 4, 1, 3, 2, 5)), (2956, (0, 3, 2, 5, 1, 4)), (3284, (0, 3, 1, 4, 2, 5)), (3404, (0, 3, 1, 5, 2, 4)), (4920, (0, 4, 3, 2, 1, 5)), (5010, (0, 2, 3, 4, 1, 5)), (5428, (0, 3, 4, 2, 1, 5)), (5458, (0, 2, 4, 3, 1, 5)), (6264, (0, 4, 3, 1, 2, 5)), (6324, (0, 3, 4, 1, 2, 5)), (6474, (0, 2, 5, 1, 3, 4)), (6534, (0, 2, 5, 1, 4, 3)), (6801, (0, 1, 4, 3, 2, 5)), (6921, (0, 1, 5, 2, 3, 4)), (7249, (0, 1, 3, 4, 2, 5)), (7429, (0, 1, 5, 2, 4, 3)), (8888, (0, 4, 1, 2, 3, 5)), (9098, (0, 2, 3, 5, 1, 4)), (9336, (0, 4, 2, 1, 3, 5)), (9426, (0, 2, 4, 1, 3, 5)), (9516, (0, 3, 5, 1, 2, 4)), (9606, (0, 2, 4, 1, 5, 3)), (9873, (0, 1, 4, 2, 3, 5)), (9993, (0, 1, 5, 3, 2, 4)), (10412, (0, 3, 5, 2, 1, 4)), (10442, (0, 2, 5, 3, 1, 4)), (11337, (0, 1, 3, 5, 2, 4)), (11397, (0, 1, 4, 2, 5, 3)), (12466, (0, 2, 1, 4, 3, 5)), (12586, (0, 2, 1, 5, 3, 4)), (13361, (0, 1, 2, 4, 3, 5)), (13571, (0, 1, 5, 3, 4, 2)), (14377, (0, 1, 2, 5, 3, 4)), (14467, (0, 1, 4, 3, 5, 2)), (17076, (0, 3, 2, 1, 4, 5)), (17106, (0, 2, 3, 1, 4, 5)), (17196, (0, 3, 2, 1, 5, 4)), (17226, (0, 2, 3, 1, 5, 4)), (17524, (0, 3, 1, 2, 4, 5)), (17734, (0, 2, 4, 5, 1, 3)), (18001, (0, 1, 3, 2, 4, 5)), (18181, (0, 1, 5, 4, 2, 3)), (18540, (0, 3, 1, 2, 5, 4)), (18630, (0, 2, 5, 4, 1, 3)), (19017, (0, 1, 3, 2, 5, 4)), (19077, (0, 1, 4, 5, 2, 3)), (20594, (0, 2, 1, 3, 4, 5)), (20774, (0, 2, 1, 5, 4, 3)), (21041, (0, 1, 2, 3, 4, 5)), (21251, (0, 1, 5, 4, 3, 2)), (22565, (0, 1, 2, 5, 4, 3)), (22595, (0, 1, 3, 4, 5, 2)), (24682, (0, 2, 1, 3, 5, 4)), (24742, (0, 2, 1, 4, 5, 3)), (25129, (0, 1, 2, 3, 5, 4)), (25219, (0, 1, 4, 5, 3, 2)), (25637, (0, 1, 2, 4, 5, 3)), (25667, (0, 1, 3, 5, 4, 2))]
def bipK24List : List (Nat × Perm6Tuple) := [(510, (0, 1, 2, 3, 4, 5)), (3645, (0, 2, 1, 3, 4, 5)), (4035, (1, 2, 0, 3, 4, 5)), (12891, (0, 3, 1, 2, 4, 5)), (13221, (1, 3, 0, 2, 4, 5)), (15462, (2, 3, 0, 1, 4, 5)), (15768, (4, 5, 0, 1, 2, 3)), (21655, (0, 4, 1, 2, 3, 5)), (21865, (1, 4, 0, 2, 3, 5)), (23210, (2, 4, 0, 1, 3, 5)), (23380, (3, 5, 0, 1, 2, 4)), (26316, (3, 4, 0, 1, 2, 5)), (26418, (2, 5, 0, 1, 3, 4)), (26865, (1, 5, 0, 2, 3, 4)), (26895, (0, 5, 1, 2, 3, 4))]

def bipAllMasks : List Nat :=
  (bipC4List.map Prod.fst) ++ (bipC6List.map Prod.fst) ++ (bipK24List.map Prod.fst)

inductive NatTree where
  | leaf
  | node (v : Nat) (l r : NatTree)

def NatTree.memB : NatTree → Nat → Bool
  | .leaf, _ => false
  | .node v l r, x => if x == v then true else if x < v then l.memB x else r.memB x

def NatTree.allIn : NatTree → List Nat → Bool
  | .leaf, _ => true
  | .node v l r, L => L.any (· == v) && l.allIn L && r.allIn L

private lemma NatTree.mem_of_memB (t : NatTree) (L : List Nat) (hall : t.allIn L = true) (x : Nat)
    (hx : t.memB x = true) : x ∈ L := by
  induction t with
  | leaf => simp [NatTree.memB] at hx
  | node v l r ihl ihr =>
    simp only [NatTree.allIn, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hall
    simp only [NatTree.memB] at hx
    split_ifs at hx with h1 h2
    · rcases hall.1.1 with ⟨y, hy, hyx⟩
      rw [beq_iff_eq.mp h1, ← hyx]; exact hy
    · exact ihl hall.1.2 hx
    · exact ihr hall.2 hx

def bipTree : NatTree := (.node 10442 (.node 4768 (.node 2097 (.node 549 (.node 306 (.node 170 (.node 102 .leaf .leaf) (.node 204 .leaf .leaf)) (.node 408 (.node 340 .leaf .leaf) (.node 510 .leaf .leaf))) (.node 1548 (.node 1065 (.node 579 .leaf .leaf) (.node 1155 .leaf .leaf)) (.node 1880 (.node 1728 .leaf .leaf) (.node 1940 .leaf .leaf)))) (.node 3404 (.node 2880 (.node 2580 (.node 2307 .leaf .leaf) (.node 2776 .leaf .leaf)) (.node 3096 (.node 2956 .leaf .leaf) (.node 3284 .leaf .leaf))) (.node 4169 (.node 3645 (.node 3456 .leaf .leaf) (.node 4035 .leaf .leaf)) (.node 4618 (.node 4229 .leaf .leaf) .leaf)))) (.node 8273 (.node 6324 (.node 5216 (.node 5010 (.node 4920 .leaf .leaf) (.node 5126 .leaf .leaf)) (.node 5458 (.node 5428 .leaf .leaf) (.node 6264 .leaf .leaf))) (.node 6921 (.node 6534 (.node 6474 .leaf .leaf) (.node 6801 .leaf .leaf)) (.node 7429 (.node 7249 .leaf .leaf) .leaf))) (.node 9516 (.node 8992 (.node 8722 (.node 8453 .leaf .leaf) (.node 8888 .leaf .leaf)) (.node 9336 (.node 9098 .leaf .leaf) (.node 9426 .leaf .leaf))) (.node 10246 (.node 9873 (.node 9606 .leaf .leaf) (.node 9993 .leaf .leaf)) (.node 10412 (.node 10336 .leaf .leaf) .leaf))))) (.node 18592 (.node 15768 (.node 13221 (.node 12466 (.node 11397 (.node 11337 .leaf .leaf) (.node 12312 .leaf .leaf)) (.node 12672 (.node 12586 .leaf .leaf) (.node 12891 .leaf .leaf))) (.node 14467 (.node 13571 (.node 13361 .leaf .leaf) (.node 14377 .leaf .leaf)) (.node 15462 (.node 15360 .leaf .leaf) .leaf))) (.node 17524 (.node 17106 (.node 16649 (.node 16529 .leaf .leaf) (.node 17076 .leaf .leaf)) (.node 17226 (.node 17196 .leaf .leaf) (.node 17426 .leaf .leaf))) (.node 18181 (.node 17734 (.node 17696 .leaf .leaf) (.node 18001 .leaf .leaf)) (.node 18540 (.node 18442 .leaf .leaf) .leaf)))) (.node 23210 (.node 21041 (.node 20500 (.node 19017 (.node 18630 .leaf .leaf) (.node 19077 .leaf .leaf)) (.node 20774 (.node 20594 .leaf .leaf) (.node 20800 .leaf .leaf))) (.node 22565 (.node 21655 (.node 21251 .leaf .leaf) (.node 21865 .leaf .leaf)) (.node 23040 (.node 22595 .leaf .leaf) .leaf))) (.node 25637 (.node 24742 (.node 24588 (.node 23380 .leaf .leaf) (.node 24682 .leaf .leaf)) (.node 25129 (.node 24768 .leaf .leaf) (.node 25219 .leaf .leaf))) (.node 26418 (.node 26112 (.node 25667 .leaf .leaf) (.node 26316 .leaf .leaf)) (.node 26895 (.node 26865 .leaf .leaf) .leaf))))))

private lemma bipTree_allIn : bipTree.allIn bipAllMasks = true := by decide

def swapFin6 (a b x : Fin 6) : Fin 6 :=
  if x = a then b else if x = b then a else x

private lemma equiv_swap_eq_swapFin6 (a b x : Fin 6) :
    Equiv.swap a b x = swapFin6 a b x := by
  decide +revert

def swapEdgeFast (a b k : Nat) : Nat :=
  match a, b with
  | 0, 1 => match k with | 0 => 0 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 8 | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 4 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | _ => 0
  | 0, 2 => match k with | 0 => 5 | 1 => 1 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 0 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 2 | 10 => 3 | 11 => 4 | 12 => 12 | 13 => 13 | 14 => 14 | _ => 0
  | 0, 3 => match k with | 0 => 6 | 1 => 9 | 2 => 2 | 3 => 12 | 4 => 13 | 5 => 5 | 6 => 0 | 7 => 7 | 8 => 8 | 9 => 1 | 10 => 10 | 11 => 11 | 12 => 3 | 13 => 4 | 14 => 14 | _ => 0
  | 0, 4 => match k with | 0 => 7 | 1 => 10 | 2 => 12 | 3 => 3 | 4 => 14 | 5 => 5 | 6 => 6 | 7 => 0 | 8 => 8 | 9 => 9 | 10 => 1 | 11 => 11 | 12 => 2 | 13 => 13 | 14 => 4 | _ => 0
  | 0, 5 => match k with | 0 => 8 | 1 => 11 | 2 => 13 | 3 => 14 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 0 | 9 => 9 | 10 => 10 | 11 => 1 | 12 => 12 | 13 => 2 | 14 => 3 | _ => 0
  | 1, 2 => match k with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 9 | 7 => 10 | 8 => 11 | 9 => 6 | 10 => 7 | 11 => 8 | 12 => 12 | 13 => 13 | 14 => 14 | _ => 0
  | 1, 3 => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 9 | 6 => 6 | 7 => 12 | 8 => 13 | 9 => 5 | 10 => 10 | 11 => 11 | 12 => 7 | 13 => 8 | 14 => 14 | _ => 0
  | 1, 4 => match k with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 4 | 5 => 10 | 6 => 12 | 7 => 7 | 8 => 14 | 9 => 9 | 10 => 5 | 11 => 11 | 12 => 6 | 13 => 13 | 14 => 8 | _ => 0
  | 1, 5 => match k with | 0 => 4 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0 | 5 => 11 | 6 => 13 | 7 => 14 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 5 | 12 => 12 | 13 => 6 | 14 => 7 | _ => 0
  | 2, 3 => match k with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 12 | 11 => 13 | 12 => 10 | 13 => 11 | 14 => 14 | _ => 0
  | 2, 4 => match k with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 7 | 6 => 6 | 7 => 5 | 8 => 8 | 9 => 12 | 10 => 10 | 11 => 14 | 12 => 9 | 13 => 13 | 14 => 11 | _ => 0
  | 2, 5 => match k with | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 8 | 6 => 6 | 7 => 7 | 8 => 5 | 9 => 13 | 10 => 14 | 11 => 11 | 12 => 12 | 13 => 9 | 14 => 10 | _ => 0
  | 3, 4 => match k with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | 6 => 7 | 7 => 6 | 8 => 8 | 9 => 10 | 10 => 9 | 11 => 11 | 12 => 12 | 13 => 14 | 14 => 13 | _ => 0
  | 3, 5 => match k with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 5 | 6 => 8 | 7 => 7 | 8 => 6 | 9 => 11 | 10 => 10 | 11 => 9 | 12 => 14 | 13 => 13 | 14 => 12 | _ => 0
  | 4, 5 => match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6 | 7 => 8 | 8 => 7 | 9 => 9 | 10 => 11 | 11 => 10 | 12 => 13 | 13 => 12 | 14 => 14 | _ => 0
  | _, _ => 0

private lemma swapEdgeFast_eq_bool :
    (List.finRange 6).all (fun a =>
      (List.finRange 6).all (fun b =>
        if a < b then
          (List.finRange 15).all (fun k =>
            let e := edgeAt k
            swapEdgeFast a.val b.val k.val == edgeIdx (mkEdge (swapFin6 a b e.1) (swapFin6 a b e.2)))
        else true)) = true := by
  decide

private lemma swapEdgeFast_eq (a b : Fin 6) (hlt : a < b) (k : Fin 15) :
    swapEdgeFast a.val b.val k.val =
    edgeIdx (mkEdge (Equiv.swap a b (edgeAt k).1) (Equiv.swap a b (edgeAt k).2)) := by
  have h1 := List.all_eq_true.mp swapEdgeFast_eq_bool a (List.mem_finRange a)
  have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
  rw [ite_eq_left hlt] at h2
  have h3 := List.all_eq_true.mp h2 k (List.mem_finRange k)
  rw [beq_iff_eq] at h3
  rw [h3, equiv_swap_eq_swapFin6, equiv_swap_eq_swapFin6]

def swapMask (a b : Fin 6) (m : Nat) : Nat :=
  (List.finRange 15).foldl (fun acc k =>
    if ((m >>> k.val) &&& 1) == 1 then acc ||| (1 <<< swapEdgeFast a.val b.val k.val) else acc) 0

def swapMaskFast (a b m : Nat) : Nat :=
  let f (acc k : Nat) : Nat :=
    if ((m >>> k) &&& 1) == 1 then acc ||| (1 <<< swapEdgeFast a b k) else acc
  f (f (f (f (f (f (f (f (f (f (f (f (f (f (f 0 0) 1) 2) 3) 4) 5) 6) 7) 8) 9) 10) 11) 12) 13) 14

private lemma swapMask_eq_fast (a b : Fin 6) (m : Nat) :
    swapMask a b m = swapMaskFast a.val b.val m := by
  have hfr15 : List.finRange 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  unfold swapMask swapMaskFast
  rw [hfr15]
  rfl

def listToMask (l : List (Fin 15)) : Nat :=
  l.foldl (fun acc k => acc ||| (1 <<< k.val)) 0

def edgesToMask (H : Finset (Fin 6 × Fin 6)) : Nat :=
  listToMask ((List.finRange 15).filter fun k => decide (edgeAt k ∈ H))

private lemma testBit_one_shiftLeft (a j : Nat) :
    (1 <<< a).testBit j = decide (a = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = j
  · subst h; simp [Nat.testBit]
  · by_cases hle : a ≤ j
    · have hne : j - a ≠ 0 := by omega
      cases hs : j - a with
      | zero => exact absurd hs hne
      | succ n =>
        have hshr : 1 >>> (n + 1) = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega)
        simp [hle, h, Nat.testBit, hshr]
    · simp [hle, h]

private lemma testBit_listToMask (l : List (Fin 15)) (j : Nat) :
    (listToMask l).testBit j = l.any (fun k => decide (k.val = j)) := by
  have hgen : ∀ (l : List (Fin 15)) (acc : Nat),
      (l.foldl (fun a k => a ||| (1 <<< k.val)) acc).testBit j =
      (acc.testBit j || l.any (fun k => decide (k.val = j))) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_assoc]
  unfold listToMask
  rw [hgen, Nat.zero_testBit, Bool.false_or]

private lemma maskToEdges_edgesToMask {H : Finset (Fin 6 × Fin 6)} (hH : H ⊆ edgeFinset 6) :
    maskToEdges (edgesToMask H) = H := by
  ext e
  unfold maskToEdges edgesToMask
  simp only [Finset.mem_filter, bit_eq_testBit, testBit_listToMask, List.any_eq_true,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨he, k, hkH, hkeq⟩
    have hek : edgeAt k = e := by
      have h1 := edgeAt_edgeIdx he
      have h2 : (⟨edgeIdx e, edgeIdx_lt15 he⟩ : Fin 15) = k := Fin.ext hkeq.symm
      rw [h2] at h1; exact h1
    rwa [← hek]
  · intro heH
    have he := hH heH
    refine ⟨he, ⟨edgeIdx e, edgeIdx_lt15 he⟩, by rwa [edgeAt_edgeIdx he], rfl⟩

private lemma edgesToMask_permEdges_swap (a b : Fin 6) (hlt : a < b) {H : Finset (Fin 6 × Fin 6)}
    (hH : H ⊆ edgeFinset 6) :
    edgesToMask (permEdges (Equiv.swap a b) H) = swapMask a b (edgesToMask H) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hbitH : ∀ k : Fin 15, (((edgesToMask H >>> k.val) &&& 1) == 1) = decide (edgeAt k ∈ H) := by
    intro k
    rw [bit_eq_testBit]
    unfold edgesToMask
    rw [testBit_listToMask]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨k', hk'H, heq⟩; rw [← Fin.ext heq]; exact hk'H
    · intro hkH; exact ⟨k, hkH, rfl⟩
  have hswapBit : ∀ (l : List (Fin 15)) (acc : Nat),
      (l.foldl (fun a_1 k =>
        if decide (edgeAt k ∈ H) = true then
          a_1 ||| 1 <<< swapEdgeFast a.val b.val k.val
        else a_1) acc).testBit j =
      (acc.testBit j || l.any fun k =>
        decide (edgeAt k ∈ H) &&
        decide (edgeIdx (mkEdge (Equiv.swap a b (edgeAt k).1) (Equiv.swap a b (edgeAt k).2)) = j)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.any_cons]
      by_cases hm : edgeAt hd ∈ H
      · simp only [hm, decide_true, ↓reduceIte, Bool.true_and]
        rw [ih, Nat.testBit_or, testBit_one_shiftLeft, swapEdgeFast_eq a b hlt hd, Bool.or_assoc]
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
        exact ih acc
  unfold swapMask
  simp_rw [hbitH]
  rw [hswapBit, Nat.zero_testBit, Bool.false_or]
  unfold edgesToMask
  rw [testBit_listToMask]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, permEdges, Finset.mem_image]
  constructor
  · rintro ⟨k, ⟨e, heH, heq⟩, rfl⟩
    have heE := hH heH
    refine ⟨⟨edgeIdx e, edgeIdx_lt15 heE⟩, by rwa [edgeAt_edgeIdx heE], ?_⟩
    rw [edgeAt_edgeIdx heE, heq, edgeIdx_edgeAt]
  · rintro ⟨k, hkH, rfl⟩
    have hmem : mkEdge (Equiv.swap a b (edgeAt k).1) (Equiv.swap a b (edgeAt k).2) ∈ edgeFinset 6 :=
      mkEdge_mem_edgeFinset (fun h => ne_of_lt (Finset.mem_filter.mp (edgeAt_mem k)).2 ((Equiv.swap a b).injective h))
    refine ⟨⟨edgeIdx (mkEdge (Equiv.swap a b (edgeAt k).1) (Equiv.swap a b (edgeAt k).2)), edgeIdx_lt15 hmem⟩, ?_, rfl⟩
    rw [edgeAt_edgeIdx hmem]
    exact ⟨edgeAt k, hkH, rfl⟩

def checkSwapClosedB : Bool :=
  [0, 1, 2, 3, 4, 5].all fun a =>
    [0, 1, 2, 3, 4, 5].all fun b =>
      if a < b then bipAllMasks.all fun m => bipTree.memB (swapMaskFast a b m) else true

private lemma checkSwapClosedB_eq : checkSwapClosedB = true := by decide

private lemma bipAllMasks_swap_closed_lt :
    ∀ a b : Fin 6, a < b → ∀ m ∈ bipAllMasks, swapMask a b m ∈ bipAllMasks := by
  intro a b hlt m hm
  rw [swapMask_eq_fast]
  have ha : a.val ∈ ([0, 1, 2, 3, 4, 5] : List Nat) := by fin_cases a <;> decide
  have hb : b.val ∈ ([0, 1, 2, 3, 4, 5] : List Nat) := by fin_cases b <;> decide
  have h1 := List.all_eq_true.mp checkSwapClosedB_eq a.val ha
  have h2 := List.all_eq_true.mp h1 b.val hb
  rw [ite_eq_left (Fin.lt_def.mp hlt)] at h2
  have h3 := List.all_eq_true.mp h2 m hm
  exact bipTree.mem_of_memB bipAllMasks bipTree_allIn _ h3

private lemma bipAllMasks_swap_closed (a b : Fin 6) {H : Finset (Fin 6 × Fin 6)}
    (hH : H ⊆ edgeFinset 6) (hm : edgesToMask H ∈ bipAllMasks) :
    edgesToMask (permEdges (Equiv.swap a b) H) ∈ bipAllMasks := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [edgesToMask_permEdges_swap a b hlt hH]
    exact bipAllMasks_swap_closed_lt a b hlt _ hm
  · have h1 : permEdges (Equiv.swap a a) H = H := by
      simp only [Equiv.swap_self]
      ext e; simp only [permEdges, Finset.mem_image]
      exact ⟨fun ⟨e0, he0, heq⟩ => by rw [← heq]; simpa [mkEdge, (Finset.mem_filter.mp (hH he0)).2] using he0,
             fun he => ⟨e, he, by simp [mkEdge, (Finset.mem_filter.mp (hH he)).2]⟩⟩
    rwa [h1]
  · rw [Equiv.swap_comm, edgesToMask_permEdges_swap b a hgt hH]
    exact bipAllMasks_swap_closed_lt b a hgt _ hm

private lemma bipAllMasks_perm_closed (σ : Equiv.Perm (Fin 6)) {H : Finset (Fin 6 × Fin 6)}
    (hH : H ⊆ edgeFinset 6) (hm : edgesToMask H ∈ bipAllMasks) :
    edgesToMask (permEdges σ H) ∈ bipAllMasks := by
  induction σ using Equiv.Perm.swap_induction_on generalizing H with
  | one =>
    have h1 : permEdges (1 : Equiv.Perm (Fin 6)) H = H := by
      ext e
      simp only [permEdges, Equiv.Perm.coe_one, id_eq, Finset.mem_image]
      constructor
      · rintro ⟨e0, he0, rfl⟩
        have hlt : e0.1 < e0.2 := (Finset.mem_filter.mp (hH he0)).2
        simpa [mkEdge, hlt] using he0
      · intro he
        have hlt : e.1 < e.2 := (Finset.mem_filter.mp (hH he)).2
        exact ⟨e, he, by simp [mkEdge, hlt]⟩
    rwa [h1]
  | swap_mul f a b _ ih =>
    have hcomp : permEdges (Equiv.swap a b * f) H = permEdges (Equiv.swap a b) (permEdges f H) := by
      ext e
      simp only [permEdges, Finset.mem_image, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨e0, he0, rfl⟩
        refine ⟨mkEdge (f e0.1) (f e0.2), ⟨e0, he0, rfl⟩, ?_⟩
        unfold mkEdge
        have hne : Equiv.swap a b (f e0.1) ≠ Equiv.swap a b (f e0.2) :=
          fun h => ne_of_lt (Finset.mem_filter.mp (hH he0)).2 (f.injective ((Equiv.swap a b).injective h))
        by_cases h1 : f e0.1 < f e0.2 <;> by_cases h2 : Equiv.swap a b (f e0.1) < Equiv.swap a b (f e0.2) <;>
        · simp [h1, h2]; try omega
      · rintro ⟨e1, ⟨e0, he0, rfl⟩, rfl⟩
        refine ⟨e0, he0, ?_⟩
        unfold mkEdge
        have hne : Equiv.swap a b (f e0.1) ≠ Equiv.swap a b (f e0.2) :=
          fun h => ne_of_lt (Finset.mem_filter.mp (hH he0)).2 (f.injective ((Equiv.swap a b).injective h))
        by_cases h1 : f e0.1 < f e0.2 <;> by_cases h2 : Equiv.swap a b (f e0.1) < Equiv.swap a b (f e0.2) <;>
        · simp [h1, h2]; try omega
    rw [hcomp]
    exact bipAllMasks_swap_closed a b (permEdges_subset_edgeFinset f hH) (ih hH hm)

def sortedBool (k : Fin 7) (i : Fin 6) : Bool := decide (k.val ≤ i.val)

def crossEdgesIdx (k : Fin 7) : List (Fin 15) :=
  (List.finRange 15).filter fun e => sortedBool k (edgeAt e).1 != sortedBool k (edgeAt e).2

def isEulerMask (m : Nat) : Bool :=
  (List.finRange 6).all fun v =>
    ((List.finRange 15).foldl (fun acc k =>
      if ((m >>> k.val) &&& 1) == 1 && ((edgeAt k).1 == v || (edgeAt k).2 == v) then !acc else acc) false) == false

def checkSortedCrossB : Bool :=
  (List.finRange 7).all fun k =>
    (crossEdgesIdx k).sublists.all fun s =>
      let m := listToMask s
      if m == 0 || !isEulerMask m then true else bipTree.memB m

private lemma checkSortedCrossB_eq : checkSortedCrossB = true := by decide

/-- ONLY `1,090` crossing sublists total across all `k : Fin 7`! Boolean-reflected in < 0.1s! -/
private lemma sorted_cross_bipEuler_mem :
    ∀ k : Fin 7, ∀ s ∈ (crossEdgesIdx k).sublists,
      listToMask s ≠ 0 → isEulerMask (listToMask s) = true → listToMask s ∈ bipAllMasks := by
  intro k s hs hm0 heul
  have h1 := List.all_eq_true.mp checkSortedCrossB_eq k (List.mem_finRange k)
  have h2 := List.all_eq_true.mp h1 s hs
  dsimp only at h2
  have hb : (listToMask s == 0 || !isEulerMask (listToMask s)) = false := by
    simp [hm0, heul]
  rw [hb] at h2
  exact bipTree.mem_of_memB bipAllMasks bipTree_allIn (listToMask s) h2

private lemma monotone_bool_eq_sortedBool (s : Fin 6 → Bool) (hs : Monotone s) :
    ∃ k : Fin 7, s = sortedBool k := by
  have h : ∀ a0 a1 a2 a3 a4 a5 : Bool,
      let f : Fin 6 → Bool := fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
      (∀ i j : Fin 6, i ≤ j → f i ≤ f j) → ∃ k : Fin 7, ∀ i : Fin 6, f i = sortedBool k i := by
    decide
  rcases h (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> exact hs hij) with ⟨k, hk⟩
  refine ⟨k, funext fun i => ?_⟩
  fin_cases i
  · exact hk 0
  · exact hk 1
  · exact hk 2
  · exact hk 3
  · exact hk 4
  · exact hk 5

private lemma fold_xor_disjoint_union {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → Bool)
    (h : Disjoint s t) :
    (s ∪ t).fold xor false f = xor (s.fold xor false f) (t.fold xor false f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hdisj : Disjoint s' t := Disjoint.mono_left (Finset.subset_insert a s') h
    have hat : a ∉ t := Finset.disjoint_left.mp h (Finset.mem_insert_self a s')
    have haU : a ∉ s' ∪ t := by simp [ha, hat]
    rw [Finset.insert_union, Finset.fold_insert haU, Finset.fold_insert ha, ih hdisj, Bool.xor_assoc]

private lemma fold_xor8_disjoint_union {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → Fin 8)
    (h : Disjoint s t) :
    (s ∪ t).fold xor8 0 f = xor8 (s.fold xor8 0 f) (t.fold xor8 0 f) := by
  have hassoc : ∀ a b c : Fin 8, xor8 a (xor8 b c) = xor8 (xor8 a b) c := by decide
  have h0x : ∀ a : Fin 8, xor8 0 a = a := by decide
  induction s using Finset.induction_on with
  | empty => simp [h0x]
  | @insert a s' ha ih =>
    have hdisj : Disjoint s' t := Disjoint.mono_left (Finset.subset_insert a s') h
    have hat : a ∉ t := Finset.disjoint_left.mp h (Finset.mem_insert_self a s')
    have haU : a ∉ s' ∪ t := by simp [ha, hat]
    rw [Finset.insert_union, Finset.fold_insert haU, Finset.fold_insert ha, ih hdisj, hassoc]

private lemma isEulerMask_edgesToMask {H : Finset (Fin 6 × Fin 6)} (hH : H ⊆ edgeFinset 6)
    (hE : isEuler H) : isEulerMask (edgesToMask H) = true := by
  unfold isEulerMask
  simp only [List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
  intro v
  have hbit : ∀ k : Fin 15, (((edgesToMask H >>> k.val) &&& 1) == 1) = decide (edgeAt k ∈ H) := by
    intro k
    rw [bit_eq_testBit]
    unfold edgesToMask
    rw [testBit_listToMask]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨k', hk', heq⟩ => by rw [← Fin.ext heq]; exact hk', fun hk => ⟨k, hk, rfl⟩⟩
  have hfold : ∀ (l : List (Fin 15)) (acc : Bool),
      l.foldl (fun a k => if decide (edgeAt k ∈ H) && ((edgeAt k).1 == v || (edgeAt k).2 == v) then !a else a) acc =
      xor acc (l.foldr (fun k a => xor (if edgeAt k ∈ H then decide ((edgeAt k).1 = v ∨ (edgeAt k).2 = v) else false) a) false) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.foldr_cons]
      rw [ih]
      by_cases hm : edgeAt hd ∈ H <;> by_cases hv : (edgeAt hd).1 = v ∨ (edgeAt hd).2 = v <;>
        cases acc <;> cases List.foldr _ false tl <;> simp [hm, hv]
  simp_rw [hbit]
  rw [hfold, Bool.false_xor]
  have hmap :
      (List.finRange 15).foldr (fun k a => xor (if edgeAt k ∈ H then decide ((edgeAt k).1 = v ∨ (edgeAt k).2 = v) else false) a) false =
      (Finset.univ : Finset (Fin 15)).fold xor false
        ((fun e => if e ∈ H then decide (e.1 = v ∨ e.2 = v) else false) ∘ edgeAt) := rfl
  rw [hmap]
  rw [← Finset.fold_image (g := edgeAt)
    (f := fun e => if e ∈ H then decide (e.1 = v ∨ e.2 = v) else false)
    (by intro x _ y _ h; have := congrArg edgeIdx h; rw [edgeIdx_edgeAt, edgeIdx_edgeAt] at this; exact Fin.ext this)]
  have himg : (Finset.univ : Finset (Fin 15)).image edgeAt = edgeFinset 6 := by decide
  rw [himg]
  have hpart : edgeFinset 6 = H ∪ (edgeFinset 6 \ H) := (Finset.union_sdiff_of_subset hH).symm
  rw [hpart, fold_xor_disjoint_union H (edgeFinset 6 \ H) _ (by exact Finset.disjoint_sdiff)]
  have h1 : H.fold xor false (fun e => if e ∈ H then decide (e.1 = v ∨ e.2 = v) else false) = degOdd H v := by
    unfold degOdd; exact Finset.fold_congr (fun e he => ite_eq_left he)
  have h2 : (edgeFinset 6 \ H).fold xor false (fun e => if e ∈ H then decide (e.1 = v ∨ e.2 = v) else false) = false := by
    have hz : (edgeFinset 6 \ H).fold xor false (fun _ => false) = false := by
      induction (edgeFinset 6 \ H) using Finset.induction_on with
      | empty => rfl
      | @insert x s hx ih => rw [Finset.fold_insert hx, ih]; rfl
    exact (Finset.fold_congr fun e he => ite_eq_right (Finset.mem_sdiff.mp he).2).trans hz
  rw [h1, h2, Bool.xor_false]
  exact hE v

/-- Every nonempty bipartite Eulerian subgraph of `K_6` lies in `bipAllMasks`! -/
theorem bipEuler_mem_bipAllMasks {H : Finset (Fin 6 × Fin 6)}
    (hH : H ⊆ edgeFinset 6) (hne : H ≠ ∅) (hE : isEuler H) (hB : isBip H) :
    H ∈ (bipAllMasks.map maskToEdges).toFinset := by
  rcases hB with ⟨s, hs⟩
  let σ : Equiv.Perm (Fin 6) := Tuple.sort s
  rcases monotone_bool_eq_sortedBool (s ∘ σ) (Tuple.monotone_sort s) with ⟨k, hk⟩
  let H' : Finset (Fin 6 × Fin 6) := permEdges σ.symm H
  have hH'sub : H' ⊆ edgeFinset 6 := permEdges_subset_edgeFinset σ.symm hH
  have hH'ne : H' ≠ ∅ := by
    intro h0; apply hne
    have := congrArg (permEdges σ) h0
    have hinv : permEdges σ H' = H := by simpa [H'] using permEdges_inv σ.symm hH
    rw [hinv] at this; simpa [permEdges] using this
  have hH'E : isEuler H' := (isEuler_permEdges σ.symm hH).mpr hE
  have hH'Cross : ∀ e ∈ H', sortedBool k e.1 ≠ sortedBool k e.2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
    have hneq := hs e0 he0
    have hk' : ∀ i : Fin 6, sortedBool k i = s (σ i) := fun i => (congrFun hk i).symm
    rw [hk', hk']
    unfold mkEdge
    split_ifs <;> simp [hneq, Ne.symm]
  have hfiltEq :
      (List.finRange 15).filter (fun e => decide (edgeAt e ∈ H')) =
      (crossEdgesIdx k).filter (fun e => decide (edgeAt e ∈ H')) := by
    unfold crossEdgesIdx
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases hm : edgeAt e ∈ H'
    · have hc := hH'Cross (edgeAt e) hm
      simp [hm, hc]
    · simp [hm]
  have hm' : edgesToMask H' ∈ bipAllMasks := by
    unfold edgesToMask
    rw [hfiltEq]
    apply sorted_cross_bipEuler_mem k _ (List.mem_sublists.mpr (List.filter_sublist))
    · intro h0
      apply hH'ne
      have := maskToEdges_edgesToMask hH'sub
      unfold edgesToMask at this
      rw [hfiltEq, h0] at this
      rw [← this]; decide
    · rw [← hfiltEq]
      exact isEulerMask_edgesToMask hH'sub hH'E
  have hm : edgesToMask H ∈ bipAllMasks := by
    have hinv : permEdges σ H' = H := by simpa [H'] using permEdges_inv σ.symm hH
    rw [← hinv]
    exact bipAllMasks_perm_closed σ hH'sub hm'
  rw [← maskToEdges_edgesToMask hH, List.mem_toFinset]
  exact List.mem_map_of_mem hm

/-- Pure kernel checks verifying all 120 masks are distinct, nonempty, Eulerian, and match the
    canonical `C_4`, `C_6`, `K_{2,4}` orbits via Boolean reflection (zero `Finset` `decide`)! -/
private lemma maskToEdges_injective {m1 m2 : Nat} (h1 : m1 < 32768) (h2 : m2 < 32768)
    (heq : maskToEdges m1 = maskToEdges m2) : m1 = m2 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 15
  · let k : Fin 15 := ⟨j, hj⟩
    have hmem : edgeAt k ∈ maskToEdges m1 ↔ edgeAt k ∈ maskToEdges m2 := by rw [heq]
    unfold maskToEdges at hmem
    simp only [Finset.mem_filter, edgeAt_mem k, true_and, edgeIdx_edgeAt, bit_eq_testBit] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  · have hpow : 32768 ≤ 2 ^ j := by
      have h15 : 15 ≤ j := by omega
      calc 32768 = 2 ^ 15 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h15
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hpow)]

def isNodupNatB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && isNodupNatB xs

private lemma nodup_of_isNodupNatB (l : List Nat) (h : isNodupNatB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    simp only [isNodupNatB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 hd hm rfl, ih h.2⟩

private lemma bipAllMasks_lt : ∀ m ∈ bipAllMasks, m < 32768 := by
  have h : bipAllMasks.all (fun m => decide (m < 32768)) = true := by decide
  intro m hm
  exact of_decide_eq_true (List.all_eq_true.mp h m hm)

private lemma bipAllMasks_nodup : (bipAllMasks.map maskToEdges).Nodup := by
  have hnd : bipAllMasks.Nodup := nodup_of_isNodupNatB bipAllMasks (by decide)
  rw [List.nodup_map_iff_inj_on hnd]
  intro m1 hm1 m2 hm2 heq
  exact maskToEdges_injective (bipAllMasks_lt m1 hm1) (bipAllMasks_lt m2 hm2) heq

private lemma isEulerMask_iff_isEuler (m : Nat) :
    isEulerMask m = true ↔ isEuler (maskToEdges m) := by
  unfold isEulerMask isEuler
  simp only [List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
  refine forall_congr' fun v => ?_
  have hbit : ∀ k : Fin 15, (((m >>> k.val) &&& 1) == 1) = decide (edgeAt k ∈ maskToEdges m) := by
    intro k
    unfold maskToEdges
    simp only [Finset.mem_filter, edgeAt_mem k, true_and, edgeIdx_edgeAt]
    cases ((m >>> k.val) &&& 1 == 1) <;> simp
  have hfold : ∀ (l : List (Fin 15)) (acc : Bool),
      l.foldl (fun a k => if decide (edgeAt k ∈ maskToEdges m) && ((edgeAt k).1 == v || (edgeAt k).2 == v) then !a else a) acc =
      xor acc (l.foldr (fun k a => xor (if edgeAt k ∈ maskToEdges m then decide ((edgeAt k).1 = v ∨ (edgeAt k).2 = v) else false) a) false) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.foldr_cons]
      rw [ih]
      by_cases hm : edgeAt hd ∈ maskToEdges m <;> by_cases hv : (edgeAt hd).1 = v ∨ (edgeAt hd).2 = v <;>
        cases acc <;> cases List.foldr _ false tl <;> simp [hm, hv]
  simp_rw [hbit]
  rw [hfold, Bool.false_xor]
  have hmap :
      (List.finRange 15).foldr (fun k a => xor (if edgeAt k ∈ maskToEdges m then decide ((edgeAt k).1 = v ∨ (edgeAt k).2 = v) else false) a) false =
      (Finset.univ : Finset (Fin 15)).fold xor false
        ((fun e => if e ∈ maskToEdges m then decide (e.1 = v ∨ e.2 = v) else false) ∘ edgeAt) := rfl
  rw [hmap]
  rw [← Finset.fold_image (g := edgeAt)
    (f := fun e => if e ∈ maskToEdges m then decide (e.1 = v ∨ e.2 = v) else false)
    (by intro x _ y _ h; have := congrArg edgeIdx h; rw [edgeIdx_edgeAt, edgeIdx_edgeAt] at this; exact Fin.ext this)]
  have himg : (Finset.univ : Finset (Fin 15)).image edgeAt = edgeFinset 6 := by decide
  rw [himg]
  have hpart : edgeFinset 6 = maskToEdges m ∪ (edgeFinset 6 \ maskToEdges m) :=
    (Finset.union_sdiff_of_subset (maskToEdges_subset m)).symm
  rw [hpart, fold_xor_disjoint_union (maskToEdges m) (edgeFinset 6 \ maskToEdges m) _ (by exact Finset.disjoint_sdiff)]
  have h1 : (maskToEdges m).fold xor false (fun e => if e ∈ maskToEdges m then decide (e.1 = v ∨ e.2 = v) else false) = degOdd (maskToEdges m) v := by
    unfold degOdd; exact Finset.fold_congr (fun e he => ite_eq_left he)
  have h2 : (edgeFinset 6 \ maskToEdges m).fold xor false (fun e => if e ∈ maskToEdges m then decide (e.1 = v ∨ e.2 = v) else false) = false := by
    have hz : (edgeFinset 6 \ maskToEdges m).fold xor false (fun _ => false) = false := by
      induction (edgeFinset 6 \ maskToEdges m) using Finset.induction_on with
      | empty => rfl
      | @insert x s hx ih => rw [Finset.fold_insert hx, ih]; rfl
    exact (Finset.fold_congr fun e he => ite_eq_right (Finset.mem_sdiff.mp he).2).trans hz
  rw [h1, h2, Bool.xor_false]

private lemma maskToEdges_ne_empty {m : Nat} (hm0 : m ≠ 0) (hlt : m < 32768) :
    maskToEdges m ≠ ∅ := by
  intro h0
  apply hm0
  have hme : maskToEdges 0 = ∅ := by decide
  exact maskToEdges_injective hlt (by decide) (h0.trans hme.symm)

private lemma bipAllMasks_isEuler : ∀ m ∈ bipAllMasks, maskToEdges m ≠ ∅ ∧ isEuler (maskToEdges m) := by
  have h : bipAllMasks.all (fun m => (m != 0) && isEulerMask m) = true := by decide
  intro m hm
  have h1 := List.all_eq_true.mp h m hm
  simp only [Bool.and_eq_true, bne_iff_ne] at h1
  exact ⟨maskToEdges_ne_empty h1.1 (bipAllMasks_lt m hm), (isEulerMask_iff_isEuler m).mp h1.2⟩

def permMask (t : Perm6Tuple) (m : Nat) : Nat :=
  (List.finRange 15).foldl (fun acc k =>
    if ((m >>> k.val) &&& 1) == 1 then
      let e := edgeAt k
      acc ||| (1 <<< edgeIdx (mkEdge (perm6Apply t e.1) (perm6Apply t e.2)))
    else acc) 0

private lemma maskToEdges_permMask (baseM : Nat) (t : Perm6Tuple)
    (hL : ∀ i : Fin 6, perm6Inv t (perm6Apply t i) = i)
    (hR : ∀ i : Fin 6, perm6Apply t (perm6Inv t i) = i) :
    maskToEdges (permMask t baseM) = permEdges ⟨perm6Apply t, perm6Inv t, hL, hR⟩ (maskToEdges baseM) := by
  let σ : Equiv.Perm (Fin 6) := ⟨perm6Apply t, perm6Inv t, hL, hR⟩
  have hbit : ∀ j : Nat, (permMask t baseM).testBit j =
      (List.finRange 15).any (fun k =>
        (((baseM >>> k.val) &&& 1) == 1) &&
        decide (edgeIdx (mkEdge (σ (edgeAt k).1) (σ (edgeAt k).2)) = j)) := by
    intro j
    have hgen : ∀ (l : List (Fin 15)) (acc : Nat),
        (l.foldl (fun a k =>
          if ((baseM >>> k.val) &&& 1) == 1 then
            let e := edgeAt k
            a ||| 1 <<< edgeIdx (mkEdge (perm6Apply t e.1) (perm6Apply t e.2))
          else a) acc).testBit j =
        (acc.testBit j || l.any fun k =>
          (((baseM >>> k.val) &&& 1) == 1) &&
          decide (edgeIdx (mkEdge (σ (edgeAt k).1) (σ (edgeAt k).2)) = j)) := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc; simp only [List.foldl_cons, List.any_cons]
        cases hb : ((baseM >>> hd.val) &&& 1 == 1)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]; exact ih acc
        · simp only [↓reduceIte, Bool.true_and]
          rw [ih, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_assoc]; rfl
    unfold permMask
    rw [hgen, Nat.zero_testBit, Bool.false_or]
  ext e
  by_cases he : e ∈ edgeFinset 6
  · unfold maskToEdges permEdges
    simp only [Finset.mem_filter, he, true_and, bit_eq_testBit, hbit, List.any_eq_true,
      List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨k, hkbit, hkidx⟩
      refine ⟨edgeAt k, ⟨edgeAt_mem k, by simpa [edgeIdx_edgeAt] using hkbit⟩, ?_⟩
      have hmem : mkEdge (σ (edgeAt k).1) (σ (edgeAt k).2) ∈ edgeFinset 6 :=
        mkEdge_mem_edgeFinset (fun h => ne_of_lt (Finset.mem_filter.mp (edgeAt_mem k)).2 (σ.injective h))
      have := edgeAt_edgeIdx hmem
      have hfin : (⟨edgeIdx (mkEdge (σ (edgeAt k).1) (σ (edgeAt k).2)), edgeIdx_lt15 hmem⟩ : Fin 15) =
          ⟨edgeIdx e, edgeIdx_lt15 he⟩ := Fin.ext hkidx
      rw [hfin, edgeAt_edgeIdx he] at this
      exact this.symm
    · rintro ⟨e0, ⟨he0E, he0bit⟩, rfl⟩
      refine ⟨⟨edgeIdx e0, edgeIdx_lt15 he0E⟩, he0bit, ?_⟩
      rw [edgeAt_edgeIdx he0E]
  · have hnotL : e ∉ maskToEdges (permMask t baseM) := fun h => he (maskToEdges_subset _ h)
    have hnotR : e ∉ permEdges σ (maskToEdges baseM) :=
      fun h => he (permEdges_subset_edgeFinset σ (maskToEdges_subset baseM) h)
    change e ∈ maskToEdges (permMask t baseM) ↔ e ∈ permEdges σ (maskToEdges baseM)
    simp [hnotL, hnotR]

def checkOrbitB (baseM : Nat) (L : List (Nat × Perm6Tuple)) : Bool :=
  L.all fun p =>
    (List.finRange 6).all (fun i => perm6Inv p.2 (perm6Apply p.2 i) == i && perm6Apply p.2 (perm6Inv p.2 i) == i) &&
    (permMask p.2 baseM == p.1)

private lemma bipC4_check : checkOrbitB canonC4Mask bipC4List = true := by decide
private lemma bipC6_check : checkOrbitB canonC6Mask bipC6List = true := by decide
private lemma bipK24_check : checkOrbitB canonK24Mask bipK24List = true := by decide

private lemma deltaTerm_eq_of_checkOrbitB (c : Bool) (baseM : Nat) (L : List (Nat × Perm6Tuple))
    (hchk : checkOrbitB baseM L = true) :
    ∀ p ∈ L, deltaTerm c (maskToEdges p.1) = deltaTerm c (maskToEdges baseM) := by
  intro p hp
  have h1 := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq] at h1
  have hL : ∀ i : Fin 6, perm6Inv p.2 (perm6Apply p.2 i) = i := fun i => (h1.1 i).1
  have hR : ∀ i : Fin 6, perm6Apply p.2 (perm6Inv p.2 i) = i := fun i => (h1.1 i).2
  rw [← h1.2, maskToEdges_permMask baseM p.2 hL hR]
  exact deltaTerm_perm c _ (maskToEdges_subset baseM)

/-- Master Delta Collapse Theorem:
    `deltaColorDensity c = (45 * deltaTerm c canonC4 + 60 * deltaTerm c canonC6 + 15 * deltaTerm c canonK24) / (8^6 * 16^6)`! -/
theorem deltaColorDensity_eq_3orbits (c : Bool) :
    deltaColorDensity c =
      (45 * deltaTerm c canonC4 + 60 * deltaTerm c canonC6 + 15 * deltaTerm c canonK24) /
        ((8 : ℚ) ^ 6 * (16 : ℚ) ^ 6) := by
  unfold deltaColorDensity
  congr 1
  -- Swap H to the outside, restricting to bipAllFinset = (bipAllMasks.map maskToEdges).toFinset!
  set bipAllFinset : Finset (Finset (Fin 6 × Fin 6)) := (bipAllMasks.map maskToEdges).toFinset
  have hinnerW : ∀ w : Fin 6 → Fin 8,
      (1 / (2 : ℚ) ^ (E_nz w).card) *
      (∑ S ∈ (E_nz w).powerset.filter (isCoker w),
        ∑ H ∈ ((E_eq w).powerset.filter isEuler).erase ∅,
          ∑ v : Fin 6 → Fin 16,
            (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
            (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
            (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))) =
      ∑ H ∈ bipAllFinset,
        if H ⊆ E_eq w then
          (1 / (2 : ℚ) ^ (E_nz w).card) *
          ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
            ∑ v : Fin 6 → Fin 16,
              (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
              (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
              (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))
        else 0 := by
    intro w
    rw [Finset.sum_comm, Finset.mul_sum]
    have hsubEq :
        (∑ H ∈ ((E_eq w).powerset.filter isEuler).erase ∅,
          (1 / (2 : ℚ) ^ (E_nz w).card) *
          ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
            ∑ v : Fin 6 → Fin 16,
              (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
              (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
              (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2)))) =
        ∑ H ∈ bipAllFinset.filter (fun H => H ⊆ E_eq w),
          (1 / (2 : ℚ) ^ (E_nz w).card) *
          ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
            ∑ v : Fin 6 → Fin 16,
              (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
              (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
              (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2))) := by
      symm
      apply Finset.sum_subset
      · intro H hH
        rcases Finset.mem_filter.mp hH with ⟨hBipMem, hSub⟩
        rw [List.mem_toFinset, List.mem_map] at hBipMem
        rcases hBipMem with ⟨m, hm, rfl⟩
        rcases bipAllMasks_isEuler m hm with ⟨hne, heul⟩
        simp [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset, hne, hSub, heul]
      · intro H hH hNotIn
        have hnotBip : ¬ isBip H := by
          intro hb
          apply hNotIn
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hH
          have hHE : H ⊆ edgeFinset 6 := Finset.Subset.trans hH.2.1 (Finset.filter_subset _ _)
          exact Finset.mem_filter.mpr ⟨bipEuler_mem_bipAllMasks hHE hH.1 hH.2.2 hb, hH.2.1⟩
        have hzero : ∀ S : Finset (Fin 6 × Fin 6), ∀ v : Fin 6 → Fin 16,
            (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
            (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
            (∏ e ∈ E_eq w \ H, Wbase4 c (xor16 (v e.1) (v e.2))) = 0 := fun S v => by
          rw [prod_D4_eq_zero_of_not_isBip c H hnotBip v]; ring
        simp [hzero]
    rw [hsubEq, Finset.sum_filter]
  simp_rw [hinnerW]
  rw [Finset.sum_comm]
  change (∑ H ∈ bipAllFinset, deltaTerm c H) = _
  rw [List.sum_toFinset _ bipAllMasks_nodup]
  unfold bipAllMasks
  simp only [List.map_append, List.sum_append, List.map_map]
  have hC4 : (bipC4List.map (fun p => deltaTerm c (maskToEdges p.1))).sum = 45 * deltaTerm c canonC4 := by
    rw [List.map_congr_left (deltaTerm_eq_of_checkOrbitB c canonC4Mask bipC4List bipC4_check),
        List.map_const', List.sum_replicate, nsmul_eq_mul]
    have hlen : bipC4List.length = 45 := by decide
    rw [hlen]; norm_num; rfl
  have hC6 : (bipC6List.map (fun p => deltaTerm c (maskToEdges p.1))).sum = 60 * deltaTerm c canonC6 := by
    rw [List.map_congr_left (deltaTerm_eq_of_checkOrbitB c canonC6Mask bipC6List bipC6_check),
        List.map_const', List.sum_replicate, nsmul_eq_mul]
    have hlen : bipC6List.length = 60 := by decide
    rw [hlen]; norm_num; rfl
  have hK24 : (bipK24List.map (fun p => deltaTerm c (maskToEdges p.1))).sum = 15 * deltaTerm c canonK24 := by
    rw [List.map_congr_left (deltaTerm_eq_of_checkOrbitB c canonK24Mask bipK24List bipK24_check),
        List.map_const', List.sum_replicate, nsmul_eq_mul]
    have hlen : bipK24List.length = 15 := by decide
    rw [hlen]; norm_num; rfl
  change (bipC4List.map fun p => deltaTerm c (maskToEdges p.1)).sum +
         (bipC6List.map fun p => deltaTerm c (maskToEdges p.1)).sum +
         (bipK24List.map fun p => deltaTerm c (maskToEdges p.1)).sum = _
  rw [hC4, hC6, hK24]

-- ============================================================================
-- 3. Integer `d4Int`, `F4`-Walk Evaluators for C_6, K_{2,4}, and C_4
-- ============================================================================

/-- Match-table `psi4` sign `(-1)^{psi4(v, dv)}` on `F4 = {1, 3, 6, 14}` (else 0). -/
def d4Int (c : Bool) (v1 v2 : Nat) : Int :=
  let dv := x16 v1 v2
  let amp : Int := if c then 32 else -32
  match dv with
  | 1 =>
    match v1 with
    | 2 | 3 | 6 | 7 | 10 | 11 | 14 | 15 => -amp
    | _ => amp
  | 3 => amp
  | 6 =>
    match v1 with
    | 2 | 3 | 4 | 5 | 8 | 9 | 14 | 15 => -amp
    | _ => amp
  | 14 =>
    match v1 with
    | 2 | 3 | 4 | 5 | 10 | 11 | 12 | 13 => -amp
    | _ => amp
  | _ => 0

lemma d4Int_cast (c : Bool) (v1 v2 : Fin 16) : (d4Int c v1.val v2.val : ℚ) / 113 = D4 c v1 v2 := by
  have htbl : ∀ c : Bool, ∀ v1 v2 : Fin 16,
      d4Int c v1.val v2.val =
      if F4 (xor16 v1 v2) then
        (if c then 32 else -32) * (if psi4 v1 (xor16 v1 v2) then -1 else 1)
      else 0 := by decide
  rw [htbl c v1 v2]
  unfold D4 sgnQ
  dsimp only
  cases c <;> cases F4 (xor16 v1 v2) <;> cases psi4 v1 (xor16 v1 v2) <;> norm_num

def w4Int (c : Bool) : Nat → Int := if c then wr4 else wb4
def fwhtW4 (c : Bool) : Nat → Int := if c then fwhtWR4 else fwhtWB4

def f4List : List Nat := [1, 3, 6, 14]

/-- Exact integer evaluator for `canonC6` with `v0 = 0` fixed (factored `F_4`-walks + early zero pruning). -/
def evalC6Int (c : Bool) : Int :=
  let w4 := w4Int c
  f4List.foldl (fun a1 d1 =>
    let v1 := x16 0 d1
    let p1 := d4Int c 0 v1
    if p1 == 0 then a1 else
    a1 + p1 * f4List.foldl (fun a2 d2 =>
      let v2 := x16 v1 d2
      let p2 := d4Int c v1 v2 * w4 v2
      if p2 == 0 then a2 else
      a2 + p2 * f4List.foldl (fun a3 d3 =>
        let v3 := x16 v2 d3
        let p3 := d4Int c v2 v3 * w4 v3 * w4 (x16 v1 v3)
        if p3 == 0 then a3 else
        a3 + p3 * f4List.foldl (fun a4 d4 =>
          let v4 := x16 v3 d4
          let p4 := d4Int c v3 v4 * w4 v4 * w4 (x16 v1 v4) * w4 (x16 v2 v4)
          if p4 == 0 then a4 else
          a4 + p4 * f4List.foldl (fun a5 d5 =>
            let v5 := x16 v4 d5
            if v5 == 1 || v5 == 3 || v5 == 6 || v5 == 14 then
              a5 + d4Int c 0 v5 * (d4Int c v4 v5 * w4 (x16 v1 v5) * w4 (x16 v2 v5) * w4 (x16 v3 v5))
            else a5) 0) 0) 0) 0) 0

private lemma evalC6Int_true : evalC6Int true = 0 := by decide
private lemma evalC6Int_false : evalC6Int false = 293008660539163858543050752 := by decide

/-- Exact integer evaluator for `canonK24` with `v0 = 0` fixed (factored 352 tuples + zero pruning). -/
def evalK24Int (c : Bool) : Int :=
  let w4 := w4Int c
  (List.finRange 16).foldl (fun acc v1f =>
    let v1 := v1f.val
    let p0 := w4 v1
    if p0 == 0 then acc else
    let comm := f4List.filter fun x =>
      let dv := x16 v1 x
      dv == 1 || dv == 3 || dv == 6 || dv == 14
    acc + p0 * comm.foldl (fun a2 v2 =>
      let p2 := d4Int c 0 v2 * d4Int c v1 v2
      if p2 == 0 then a2 else
      a2 + p2 * comm.foldl (fun a3 v3 =>
        let p3 := d4Int c 0 v3 * d4Int c v1 v3 * w4 (x16 v2 v3)
        if p3 == 0 then a3 else
        a3 + p3 * comm.foldl (fun a4 v4 =>
          let p4 := d4Int c 0 v4 * d4Int c v1 v4 * w4 (x16 v2 v4) * w4 (x16 v3 v4)
          if p4 == 0 then a4 else
          a4 + p4 * comm.foldl (fun a5 v5 =>
            a5 + d4Int c 0 v5 * d4Int c v1 v5 * w4 (x16 v2 v5) * w4 (x16 v3 v5) * w4 (x16 v4 v5)) 0) 0) 0) 0) 0

private lemma evalK24Int_true : evalK24Int true = 0 := by decide
private lemma evalK24Int_false : evalK24Int false = 1034686832528922375480147968 := by decide

/-- Helper: list of all 40 valid `C_4` triples `(v1, v2, v3)` with `v0 = 0` and `F4` edges. -/
def c4Triples : List (Nat × Nat × Nat) :=
  f4List.flatMap fun v1 =>
    f4List.flatMap fun d2 =>
      let v2 := x16 v1 d2
      f4List.filterMap fun d3 =>
        let v3 := x16 v2 d3
        if v3 == 1 || v3 == 3 || v3 == 6 || v3 == 14 then some (v1, v2, v3) else none

def evalC4_00 (c : Bool) : Int :=
  let w4 := w4Int c
  let fw := fwhtW4 c
  c4Triples.foldl (fun acc (v1, v2, v3) =>
    let base := d4Int c 0 v1 * d4Int c v1 v2 * d4Int c v2 v3 * d4Int c 0 v3 * w4 v2 * w4 (x16 v1 v3)
    if base == 0 then acc else
    let a : Nat → Int := fun x => w4 x * w4 (x16 v1 x) * w4 (x16 v2 x) * w4 (x16 v3 x)
    acc + base * walsh16 a a fw) 0

def evalC4_01 (c : Bool) : Int :=
  let w4 := w4Int c
  c4Triples.foldl (fun acc (v1, v2, v3) =>
    let base := d4Int c 0 v1 * d4Int c v1 v2 * d4Int c v2 v3 * d4Int c 0 v3 * w4 v2 * w4 (x16 v1 v3)
    if base == 0 then acc else
    let s4 := sum16 (fun x => w4 x * w4 (x16 v1 x) * w4 (x16 v2 x) * w4 (x16 v3 x))
    acc + base * s4) 0

def coker11Pairs : List (List Nat) :=
  [[], [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3], [0, 1, 2, 3]]

def c4_11_term (c : Bool) (v1 v2 v3 : Nat) (idxL : List Nat) : Int :=
  let vs : Nat → Nat := fun i => match i with | 0 => 0 | 1 => v1 | 2 => v2 | _ => v3
  let fn : Nat → Int := fun x => idxL.foldl (fun p i => p * sgnQInt (x16 (vs i) x)) 1
  walsh16 fn fn (fwhtW4 c)

def evalC4_11 (c : Bool) : Int :=
  let w4 := w4Int c
  c4Triples.foldl (fun acc (v1, v2, v3) =>
    let base := d4Int c 0 v1 * d4Int c v1 v2 * d4Int c v2 v3 * d4Int c 0 v3 * w4 v2 * w4 (x16 v1 v3)
    if base == 0 then acc else
    acc + base * coker11Pairs.foldl (fun a2 idxL => a2 + c4_11_term c v1 v2 v3 idxL) 0) 0

def evalC4_12 (c : Bool) : Int :=
  let w4 := w4Int c
  c4Triples.foldl (fun acc (v1, v2, v3) =>
    acc + d4Int c 0 v1 * d4Int c v1 v2 * d4Int c v2 v3 * d4Int c 0 v3 * w4 v2 * w4 (x16 v1 v3)) 0

private lemma evalC4_00_true : evalC4_00 true = 0 := by decide
private lemma evalC4_00_false : evalC4_00 false = 518771065894565178605771423744 := by decide
private lemma evalC4_01_true : evalC4_01 true = 0 := by decide
private lemma evalC4_01_false : evalC4_01 false = 18865243293938089984 := by decide
private lemma evalC4_11_true : evalC4_11 true = -2323948284936192 := by decide
private lemma evalC4_11_false : evalC4_11 false = 3317967462858752 := by decide
private lemma evalC4_12_true : evalC4_12 true = -160671203328 := by decide
private lemma evalC4_12_false : evalC4_12 false = 53557067776 := by decide

-- ============================================================================
-- 4. Bridging `deltaTerm` to the Verified Integer Evaluators
-- ============================================================================

private lemma xor16_invol (a b : Fin 16) : xor16 a (xor16 a b) = b := by
  decide +revert

private lemma sum_fin16_eq_f4 (a : Fin 16) (g : Fin 16 → Int)
    (hzero : ∀ b : Fin 16, xor16 a b ≠ 1 ∧ xor16 a b ≠ 3 ∧ xor16 a b ≠ 6 ∧ xor16 a b ≠ 14 → g b = 0) :
    (∑ b : Fin 16, g b) =
      g (xor16 a 1) + g (xor16 a 3) + g (xor16 a 6) + g (xor16 a 14) := by
  let e : Fin 16 ≃ Fin 16 :=
    { toFun := xor16 a, invFun := xor16 a,
      left_inv := xor16_invol a, right_inv := xor16_invol a }
  rw [Fintype.sum_equiv e g (fun d => g (xor16 a d)) (fun b => by simp [e, xor16_invol])]
  rw [sum_fin16]
  have h : ∀ d : Fin 16, d ≠ 1 ∧ d ≠ 3 ∧ d ≠ 6 ∧ d ≠ 14 → g (xor16 a d) = 0 := fun d hd =>
    hzero (xor16 a d) (by simpa [xor16_invol] using hd)
  simp only [h 0 (by decide), h 2 (by decide), h 4 (by decide), h 5 (by decide),
    h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide),
    h 11 (by decide), h 12 (by decide), h 13 (by decide), h 15 (by decide),
    add_zero, zero_add]

private lemma d4Int_zero_of_ne_f4 (c : Bool) (a b : Fin 16)
    (h : xor16 a b ≠ 1 ∧ xor16 a b ≠ 3 ∧ xor16 a b ≠ 6 ∧ xor16 a b ≠ 14) :
    d4Int c a.val b.val = 0 := by
  revert h; revert b; revert a; revert c; decide

private lemma d4Int_zero_of_ne_f4_zero (c : Bool) (b : Fin 16)
    (h : b ≠ 1 ∧ b ≠ 3 ∧ b ≠ 6 ∧ b ≠ 14) :
    d4Int c 0 b.val = 0 := by
  revert h; revert b; revert c; decide

private lemma foldl_add_zero_of_eq {α : Type*} (l : List α) (f : α → Int) (hf : ∀ x ∈ l, f x = 0) :
    l.foldl (fun a x => a + f x) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, hf hd (List.mem_cons_self ..), zero_add]
    exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))

private lemma sum_fin16_f4_foldl (a : Fin 16) (f : Nat → Int)
    (hz : ∀ b : Fin 16, xor16 a b ≠ 1 ∧ xor16 a b ≠ 3 ∧ xor16 a b ≠ 6 ∧ xor16 a b ≠ 14 → f b.val = 0) :
    (∑ b : Fin 16, f b.val) = f4List.foldl (fun acc d => acc + f (x16 a.val d)) 0 := by
  rw [sum_fin16_eq_f4 a (fun b => f b.val) hz]
  have hx1 : (xor16 a 1).val = x16 a.val 1 := (x16_eq_xor16 a 1).symm
  have hx3 : (xor16 a 3).val = x16 a.val 3 := (x16_eq_xor16 a 3).symm
  have hx6 : (xor16 a 6).val = x16 a.val 6 := (x16_eq_xor16 a 6).symm
  have hx14 : (xor16 a 14).val = x16 a.val 14 := (x16_eq_xor16 a 14).symm
  unfold f4List
  simp only [List.foldl_cons, List.foldl_nil, zero_add, hx1, hx3, hx6, hx14]

private lemma sum_fin16_eq_foldl (f : Fin 16 → Int) :
    (∑ i : Fin 16, f i) = (List.finRange 16).foldl (fun acc i => acc + f i) 0 := by
  have hfr : List.finRange 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [Fin.sum_univ_def, hfr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.foldl_cons, List.foldl_nil, zero_add]
  ring

private lemma foldl_add_acc {α : Type*} (l : List α) (acc : Int) (f : α → Int) :
    l.foldl (fun a x => a + f x) acc = acc + l.foldl (fun a x => a + f x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (acc + f hd), ih (f hd)]
    ring

private lemma foldl_f4List_eq (g : Fin 16 → Int) :
    f4List.foldl (fun acc d => acc + g ⟨d % 16, Nat.mod_lt _ (by decide)⟩) 0 =
    g 1 + g 3 + g 6 + g 14 := by
  unfold f4List
  simp only [List.foldl_cons, List.foldl_nil, zero_add]
  rfl

private lemma foldl_f4List_shift (a : Fin 16) (g : Fin 16 → Int) :
    f4List.foldl (fun acc d => acc + g ⟨x16 a.val d % 16, Nat.mod_lt _ (by decide)⟩) 0 =
    g (xor16 a 1) + g (xor16 a 3) + g (xor16 a 6) + g (xor16 a 14) := by
  have h1 : (⟨x16 a.val 1 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = xor16 a 1 := by revert a; decide
  have h3 : (⟨x16 a.val 3 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = xor16 a 3 := by revert a; decide
  have h6 : (⟨x16 a.val 6 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = xor16 a 6 := by revert a; decide
  have h14 : (⟨x16 a.val 14 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = xor16 a 14 := by revert a; decide
  unfold f4List
  simp only [List.foldl_cons, List.foldl_nil, zero_add, h1, h3, h6, h14]

private lemma x16_lt16 (a b : Nat) : x16 a b < 16 := by
  by_cases ha : a < 16
  · by_cases hb : b < 16
    · rw [show x16 a b = (xor16 ⟨a, ha⟩ ⟨b, hb⟩).val from x16_eq_xor16 ⟨a, ha⟩ ⟨b, hb⟩]
      exact (xor16 _ _).isLt
    · obtain ⟨k, rfl⟩ : ∃ k, b = k + 16 := ⟨b - 16, by omega⟩
      have h0 : ∀ i : Fin 16, x16 i.val (k + 16) = 0 := by intro i; fin_cases i <;> rfl
      rw [h0 ⟨a, ha⟩]; decide
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 16 := ⟨a - 16, by omega⟩
    have h0 : x16 (k + 16) b = 0 := rfl
    rw [h0]; decide

private lemma sum_fin5_fin16 (g : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → Int) :
    (∑ v5 : Fin 5 → Fin 16, g (v5 0) (v5 1) (v5 2) (v5 3) (v5 4)) =
    ∑ v1 : Fin 16, ∑ v2 : Fin 16, ∑ v3 : Fin 16, ∑ v4 : Fin 16, ∑ v5 : Fin 16, g v1 v2 v3 v4 v5 := by
  let e5 : (Fin 5 → Fin 16) ≃ Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
    { toFun := fun f => (f 0, f 1, f 2, f 3, f 4)
      invFun := fun ⟨a, b, d, e, g⟩ i => match i with | 0 => a | 1 => b | 2 => d | 3 => e | 4 => g
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  refine (Fintype.sum_equiv e5 (fun f => g (f 0) (f 1) (f 2) (f 3) (f 4))
    (fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun _ => rfl)).trans ?_
  simp only [Fintype.sum_prod_type]

private lemma foldl_append_zero {α : Type*} (l1 l2 : List α) (f : α → Int) :
    (l1 ++ l2).foldl (fun a x => a + f x) 0 =
    l1.foldl (fun a x => a + f x) 0 + l2.foldl (fun a x => a + f x) 0 := by
  rw [List.foldl_append, foldl_add_acc]

/-- Reusable `C_4` triple collapse lemma: converts any `Fin 16^3` sum weighted by `C_4` edges
    into `c4Triples.foldl`! -/
private lemma sum_c4_eq_c4Triples (c : Bool) (body : Nat → Nat → Nat → Int) :
    (∑ v1 : Fin 16, ∑ v2 : Fin 16, ∑ v3 : Fin 16,
      d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
      w4Int c v2.val * w4Int c (x16 v1.val v3.val) * body v1.val v2.val v3.val) =
    c4Triples.foldl (fun acc (v1, v2, v3) =>
      let base := d4Int c 0 v1 * d4Int c v1 v2 * d4Int c v2 v3 * d4Int c 0 v3 * w4Int c v2 * w4Int c (x16 v1 v3)
      if base == 0 then acc else acc + base * body v1 v2 v3) 0 := by
  -- First eliminate short-circuit `if base == 0` and normalize tuple projection
  let stepF : (Nat × Nat × Nat) → Int := fun x =>
    d4Int c 0 x.1 * d4Int c x.1 x.2.1 * d4Int c x.2.1 x.2.2 * d4Int c 0 x.2.2 *
      w4Int c x.2.1 * w4Int c (x16 x.1 x.2.2) * body x.1 x.2.1 x.2.2
  have hnoShort :
      ∀ (l : List (Nat × Nat × Nat)) (acc : Int),
        l.foldl (fun a (v1, v2, v3) =>
          let base := d4Int c 0 v1 * d4Int c v1 v2 * d4Int c v2 v3 * d4Int c 0 v3 * w4Int c v2 * w4Int c (x16 v1 v3)
          if base == 0 then a else a + base * body v1 v2 v3) acc =
        l.foldl (fun a x => a + stepF x) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons hd tl ih =>
      rcases hd with ⟨v1, v2, v3⟩
      intro acc
      simp only [List.foldl_cons, stepF]
      set base := d4Int c 0 v1 * d4Int c v1 v2 * d4Int c v2 v3 * d4Int c 0 v3 * w4Int c v2 * w4Int c (x16 v1 v3)
      by_cases h0 : (base == 0) = true
      · rw [ite_eq_left h0]
        have hb0 : base = 0 := beq_iff_eq.mp h0
        rw [hb0, zero_mul, add_zero]
        exact ih acc
      · rw [ite_eq_right h0]
        exact ih (acc + base * body v1 v2 v3)
  rw [hnoShort]
  -- Apply sum_fin16_eq_f4 three times (v1 from 0, v2 from v1, v3 from v2), then drop non-F4 v3!
  have hv1 : ∀ v1 : Fin 16,
      (∑ v2 : Fin 16, ∑ v3 : Fin 16,
        d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
        w4Int c v2.val * w4Int c (x16 v1.val v3.val) * body v1.val v2.val v3.val) =
      (f4List.flatMap fun d2 =>
        let v2 := x16 v1.val d2
        f4List.filterMap fun d3 =>
          let v3 := x16 v2 d3
          if v3 == 1 || v3 == 3 || v3 == 6 || v3 == 14 then some (v1.val, v2, v3) else none).foldl
        (fun a x => a + stepF x) 0 := by
    intro v1
    have hinner2 : ∀ v2 : Fin 16,
        (∑ v3 : Fin 16,
          d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
          w4Int c v2.val * w4Int c (x16 v1.val v3.val) * body v1.val v2.val v3.val) =
        (f4List.filterMap fun d3 =>
          let v3 := x16 v2.val d3
          if v3 == 1 || v3 == 3 || v3 == 6 || v3 == 14 then some (v1.val, v2.val, v3) else none).foldl
          (fun a x => a + stepF x) 0 := by
      intro v2
      rw [sum_fin16_eq_f4 v2 _ (fun v3 hv3 => by rw [d4Int_zero_of_ne_f4 c v2 v3 hv3]; ring)]
      have hfm : ∀ (l : List Nat) (acc : Int),
          (l.filterMap fun d3 =>
            let v3 := x16 v2.val d3
            if v3 == 1 || v3 == 3 || v3 == 6 || v3 == 14 then some (v1.val, v2.val, v3) else none).foldl
            (fun a x => a + stepF x) acc =
          l.foldl (fun a d3 =>
            let v3 := x16 v2.val d3
            a + d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3 * d4Int c 0 v3 *
                w4Int c v2.val * w4Int c (x16 v1.val v3) * body v1.val v2.val v3) acc := by
        intro l
        induction l with
        | nil => intro acc; rfl
        | cons hd tl ih =>
          intro acc
          simp only [List.filterMap_cons, List.foldl_cons]
          by_cases hf : (x16 v2.val hd == 1 || x16 v2.val hd == 3 || x16 v2.val hd == 6 || x16 v2.val hd == 14) = true
          · simp only [hf, ↓reduceIte, List.foldl_cons, stepF]
            exact ih _
          · simp only [hf, Bool.false_eq_true, ↓reduceIte]
            have hz : d4Int c 0 (x16 v2.val hd) = 0 := by
              unfold d4Int
              have h0x : x16 0 (x16 v2.val hd) = x16 v2.val hd := by
                have hlt : x16 v2.val hd < 16 := x16_lt16 v2.val hd
                have : ∀ y : Fin 16, x16 0 y.val = y.val := by decide
                exact this ⟨x16 v2.val hd, hlt⟩
              rw [h0x]
              have hne1 : x16 v2.val hd ≠ 1 := fun h => hf (by simp [h])
              have hne3 : x16 v2.val hd ≠ 3 := fun h => hf (by simp [h])
              have hne6 : x16 v2.val hd ≠ 6 := fun h => hf (by simp [h])
              have hne14 : x16 v2.val hd ≠ 14 := fun h => hf (by simp [h])
              cases h : x16 v2.val hd with
              | zero => rfl
              | succ n =>
                match n with
                | 0 => exact absurd h hne1
                | 2 => exact absurd h hne3
                | 5 => exact absurd h hne6
                | 13 => exact absurd h hne14
                | 1 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 14 => rfl
            rw [hz, mul_zero, zero_mul, zero_mul, zero_mul, add_zero]
            exact ih acc
      rw [hfm]
      have hx1 : (xor16 v2 1).val = x16 v2.val 1 := (x16_eq_xor16 v2 1).symm
      have hx3 : (xor16 v2 3).val = x16 v2.val 3 := (x16_eq_xor16 v2 3).symm
      have hx6 : (xor16 v2 6).val = x16 v2.val 6 := (x16_eq_xor16 v2 6).symm
      have hx14 : (xor16 v2 14).val = x16 v2.val 14 := (x16_eq_xor16 v2 14).symm
      unfold f4List
      simp only [List.foldl_cons, List.foldl_nil, zero_add, hx1, hx3, hx6, hx14]
    rw [sum_fin16_eq_f4 v1 _ (fun v2 hv2 => by
      simp [d4Int_zero_of_ne_f4 c v1 v2 hv2])]
    rw [hinner2, hinner2, hinner2, hinner2]
    have hx1 : (xor16 v1 1).val = x16 v1.val 1 := (x16_eq_xor16 v1 1).symm
    have hx3 : (xor16 v1 3).val = x16 v1.val 3 := (x16_eq_xor16 v1 3).symm
    have hx6 : (xor16 v1 6).val = x16 v1.val 6 := (x16_eq_xor16 v1 6).symm
    have hx14 : (xor16 v1 14).val = x16 v1.val 14 := (x16_eq_xor16 v1 14).symm
    simp only [hx1, hx3, hx6, hx14, f4List, List.flatMap_cons, List.flatMap_nil, List.append_nil, foldl_append_zero]
    ring
  rw [sum_fin16_eq_f4 0 _ (fun v1 hv1 => by
    have h0x : xor16 0 v1 = v1 := by revert v1; decide
    rw [h0x] at hv1
    simp [d4Int_zero_of_ne_f4_zero c v1 hv1])]
  rw [hv1, hv1, hv1, hv1]
  have hz1 : (xor16 0 1).val = 1 := by decide
  have hz3 : (xor16 0 3).val = 3 := by decide
  have hz6 : (xor16 0 6).val = 6 := by decide
  have hz14 : (xor16 0 14).val = 14 := by decide
  simp only [hz1, hz3, hz6, hz14, c4Triples, f4List, List.flatMap_cons, List.flatMap_nil, List.append_nil, foldl_append_zero]
  ring

-- ============================================================================
-- 4a. Exact Evaluation of `deltaTerm c canonC6`
-- ============================================================================

private lemma if_beq_zero_add_mul (a p x : Int) :
    (if p == 0 then a else a + p * x) = a + p * x := by
  by_cases h : (p == 0) = true
  · rw [ite_eq_left h, beq_iff_eq.mp h, zero_mul, add_zero]
  · rw [ite_eq_right h]

private lemma if_f4_add_d4_x16 (c : Bool) (a : Int) (u d : Nat) (x : Int) :
    (if x16 u d == 1 || x16 u d == 3 || x16 u d == 6 || x16 u d == 14 then
      a + d4Int c 0 (x16 u d) * x
    else a) = a + d4Int c 0 (x16 u d) * x := by
  by_cases h : (x16 u d == 1 || x16 u d == 3 || x16 u d == 6 || x16 u d == 14) = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have hlt := x16_lt16 u d
    have hne1 : (⟨x16 u d, hlt⟩ : Fin 16) ≠ 1 := fun heq => h (by simp [Fin.ext_iff] at heq; simp [heq])
    have hne3 : (⟨x16 u d, hlt⟩ : Fin 16) ≠ 3 := fun heq => h (by simp [Fin.ext_iff] at heq; simp [heq])
    have hne6 : (⟨x16 u d, hlt⟩ : Fin 16) ≠ 6 := fun heq => h (by simp [Fin.ext_iff] at heq; simp [heq])
    have hne14 : (⟨x16 u d, hlt⟩ : Fin 16) ≠ 14 := fun heq => h (by simp [Fin.ext_iff] at heq; simp [heq])
    have hz : d4Int c 0 (x16 u d) = 0 := d4Int_zero_of_ne_f4_zero c ⟨x16 u d, hlt⟩ ⟨hne1, hne3, hne6, hne14⟩
    rw [hz, zero_mul, add_zero]

private lemma canonC6_sub_E_eq_iff (w : Fin 6 → Fin 8) :
    canonC6 ⊆ E_eq w ↔ ∀ i : Fin 6, w i = w 0 := by
  constructor
  · intro h i
    have hmem : ∀ a b : Fin 6, (a, b) ∈ canonC6 → w a = w b := fun a b hm =>
      (Finset.mem_filter.mp (h hm)).2
    have h01 : w 0 = w 1 := hmem 0 1 (by decide)
    have h12 : w 1 = w 2 := hmem 1 2 (by decide)
    have h23 : w 2 = w 3 := hmem 2 3 (by decide)
    have h34 : w 3 = w 4 := hmem 3 4 (by decide)
    have h45 : w 4 = w 5 := hmem 4 5 (by decide)
    fin_cases i <;> simp_all
  · intro h e he
    have heE : e ∈ edgeFinset 6 := maskToEdges_subset canonC6Mask he
    simp only [E_eq, Finset.mem_filter, heE, true_and]
    rw [h e.1, h e.2]

theorem deltaTerm_canonC6 (c : Bool) :
    deltaTerm c canonC6 =
      (8 * 16 / (113 : ℚ) ^ 15) * (evalC6Int c : ℚ) := by
  unfold deltaTerm
  have hconstW : ∀ t : Fin 8, E_nz (fun _ : Fin 6 => t) = ∅ ∧ E_eq (fun _ : Fin 6 => t) = edgeFinset 6 := by
    intro t; constructor <;> ext e <;> simp [E_nz, E_eq]
  have hsumW :
      (∑ w : Fin 6 → Fin 8,
        if canonC6 ⊆ E_eq w then
          (1 / (2 : ℚ) ^ (E_nz w).card) *
          ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
            ∑ v : Fin 6 → Fin 16,
              (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
              (∏ e ∈ canonC6, D4 c (v e.1) (v e.2)) *
              (∏ e ∈ E_eq w \ canonC6, Wbase4 c (xor16 (v e.1) (v e.2)))
        else 0) =
      8 * ∑ v : Fin 6 → Fin 16,
        (∏ e ∈ canonC6, D4 c (v e.1) (v e.2)) *
        (∏ e ∈ edgeFinset 6 \ canonC6, Wbase4 c (xor16 (v e.1) (v e.2))) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin 6 → Fin 8)).filter (fun w => canonC6 ⊆ E_eq w) =
        (Finset.univ : Finset (Fin 8)).image (fun t _ => t) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, canonC6_sub_E_eq_iff]
      constructor
      · intro h; exact ⟨w 0, funext fun i => (h i).symm⟩
      · rintro ⟨t, rfl⟩ i; rfl
    rw [hfilt, Finset.sum_image (fun t1 _ t2 _ h => congrFun h 0)]
    have hterm : ∀ t : Fin 8,
        (1 / (2 : ℚ) ^ (E_nz (fun _ : Fin 6 => t)).card) *
        (∑ S ∈ (E_nz (fun _ : Fin 6 => t)).powerset.filter (isCoker (fun _ : Fin 6 => t)),
          ∑ v : Fin 6 → Fin 16,
            (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
            (∏ e ∈ canonC6, D4 c (v e.1) (v e.2)) *
            (∏ e ∈ E_eq (fun _ : Fin 6 => t) \ canonC6, Wbase4 c (xor16 (v e.1) (v e.2)))) =
        ∑ v : Fin 6 → Fin 16,
          (∏ e ∈ canonC6, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ edgeFinset 6 \ canonC6, Wbase4 c (xor16 (v e.1) (v e.2))) := by
      intro t
      rw [(hconstW t).1, (hconstW t).2]
      have hcok : (∅ : Finset (Fin 6 × Fin 6)).powerset.filter (isCoker (fun _ : Fin 6 => t)) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro rfl i; rfl
      rw [hcok]
      simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h8 : ((8 : Nat) : ℚ) = 8 := by norm_num
    rw [h8]
  rw [hsumW]
  have h16 := sum_v_fix_v0 c ∅ canonC6 (edgeFinset 6 \ canonC6) (maskToEdges_subset _) (by decide)
  simp only [Finset.prod_empty, one_mul] at h16
  rw [h16]
  have hlistC6 : canonC6 = {(0,1), (1,2), (2,3), (3,4), (4,5), (0,5)} := by decide
  have hlistRest : edgeFinset 6 \ canonC6 = {(0,2), (0,3), (0,4), (1,3), (1,4), (1,5), (2,4), (2,5), (3,5)} := by decide
  have hterm5 : ∀ v5 : Fin 5 → Fin 16,
      let v := consZero16 v5
      (∏ e ∈ canonC6, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ edgeFinset 6 \ canonC6, Wbase4 c (xor16 (v e.1) (v e.2))) =
      (1 / (113 : ℚ) ^ 15) *
      ((d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val *
        d4Int c (v5 2).val (v5 3).val * d4Int c (v5 3).val (v5 4).val * d4Int c 0 (v5 4).val *
        w4Int c (v5 1).val * w4Int c (v5 2).val * w4Int c (v5 3).val *
        w4Int c (x16 (v5 0).val (v5 2).val) * w4Int c (x16 (v5 0).val (v5 3).val) * w4Int c (x16 (v5 0).val (v5 4).val) *
        w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 4).val) * w4Int c (x16 (v5 2).val (v5 4).val) : Int) : ℚ) := by
    intro v5
    dsimp only
    rw [hlistRest, hlistC6]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton]
    have hc0 : consZero16 v5 0 = 0 := rfl
    have hc1 : consZero16 v5 1 = v5 0 := rfl
    have hc2 : consZero16 v5 2 = v5 1 := rfl
    have hc3 : consZero16 v5 3 = v5 2 := rfl
    have hc4 : consZero16 v5 4 = v5 3 := rfl
    have hc5 : consZero16 v5 5 = v5 4 := rfl
    have h0x : ∀ x : Fin 16, xor16 0 x = x := by decide
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, h0x, ← d4Int_cast, wbase4_eq_int, ← x16_eq_xor16, Fin.val_zero]
    unfold w4Int
    cases c <;> (simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring)
  simp_rw [hterm5, ← Finset.mul_sum]
  have hcoef : (8 : ℚ) * (16 * ((1 / (113 : ℚ) ^ 15) *
      ∑ v5 : Fin 5 → Fin 16,
        ((d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val *
          d4Int c (v5 2).val (v5 3).val * d4Int c (v5 3).val (v5 4).val * d4Int c 0 (v5 4).val *
          w4Int c (v5 1).val * w4Int c (v5 2).val * w4Int c (v5 3).val *
          w4Int c (x16 (v5 0).val (v5 2).val) * w4Int c (x16 (v5 0).val (v5 3).val) * w4Int c (x16 (v5 0).val (v5 4).val) *
          w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 4).val) * w4Int c (x16 (v5 2).val (v5 4).val) : Int) : ℚ))) =
      (8 * 16 / (113 : ℚ) ^ 15) *
      ((∑ v5 : Fin 5 → Fin 16,
        d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val *
        d4Int c (v5 2).val (v5 3).val * d4Int c (v5 3).val (v5 4).val * d4Int c 0 (v5 4).val *
        w4Int c (v5 1).val * w4Int c (v5 2).val * w4Int c (v5 3).val *
        w4Int c (x16 (v5 0).val (v5 2).val) * w4Int c (x16 (v5 0).val (v5 3).val) * w4Int c (x16 (v5 0).val (v5 4).val) *
        w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 4).val) * w4Int c (x16 (v5 2).val (v5 4).val) : Int) : ℚ) := by
    push_cast; ring
  rw [hcoef]
  congr 1
  norm_cast
  -- Convert Fin 5 → Fin 16 sum to nested ∑ v1..v5 and match evalC6Int c!
  rw [sum_fin5_fin16 (fun v1 v2 v3 v4 v5 =>
      d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val *
      d4Int c v3.val v4.val * d4Int c v4.val v5.val * d4Int c 0 v5.val *
      w4Int c v2.val * w4Int c v3.val * w4Int c v4.val *
      w4Int c (x16 v1.val v3.val) * w4Int c (x16 v1.val v4.val) * w4Int c (x16 v1.val v5.val) *
      w4Int c (x16 v2.val v4.val) * w4Int c (x16 v2.val v5.val) * w4Int c (x16 v3.val v5.val))]
  -- Factor p1..p4 out of inner sums, collapse all 5 Fin 16 sums via sum_fin16_f4_foldl!
  have hrearr : ∀ v1 v2 v3 v4 v5 : Fin 16,
      d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val *
      d4Int c v3.val v4.val * d4Int c v4.val v5.val * d4Int c 0 v5.val *
      w4Int c v2.val * w4Int c v3.val * w4Int c v4.val *
      w4Int c (x16 v1.val v3.val) * w4Int c (x16 v1.val v4.val) * w4Int c (x16 v1.val v5.val) *
      w4Int c (x16 v2.val v4.val) * w4Int c (x16 v2.val v5.val) * w4Int c (x16 v3.val v5.val) =
      d4Int c 0 v1.val *
      ((d4Int c v1.val v2.val * w4Int c v2.val) *
      ((d4Int c v2.val v3.val * w4Int c v3.val * w4Int c (x16 v1.val v3.val)) *
      ((d4Int c v3.val v4.val * w4Int c v4.val * w4Int c (x16 v1.val v4.val) * w4Int c (x16 v2.val v4.val)) *
      (d4Int c 0 v5.val * (d4Int c v4.val v5.val * w4Int c (x16 v1.val v5.val) * w4Int c (x16 v2.val v5.val) * w4Int c (x16 v3.val v5.val)))))) := by
    intro _ _ _ _ _; ring
  simp_rw [hrearr, ← Finset.mul_sum]
  have h5 : ∀ v1 v2 v3 v4 : Fin 16,
      (∑ v5 : Fin 16, d4Int c 0 v5.val * (d4Int c v4.val v5.val * w4Int c (x16 v1.val v5.val) * w4Int c (x16 v2.val v5.val) * w4Int c (x16 v3.val v5.val))) =
      f4List.foldl (fun a5 d5 =>
        let v5 := x16 v4.val d5
        a5 + d4Int c 0 v5 * (d4Int c v4.val v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5))) 0 :=
    fun v1 v2 v3 v4 => sum_fin16_f4_foldl v4
      (fun v5 => d4Int c 0 v5 * (d4Int c v4.val v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5)))
      (fun v5 hv5 => by rw [d4Int_zero_of_ne_f4 c v4 v5 hv5]; ring)
  simp_rw [h5]
  have h4 : ∀ v1 v2 v3 : Fin 16,
      (∑ v4 : Fin 16, (d4Int c v3.val v4.val * w4Int c v4.val * w4Int c (x16 v1.val v4.val) * w4Int c (x16 v2.val v4.val)) *
        f4List.foldl (fun a5 d5 =>
          let v5 := x16 v4.val d5
          a5 + d4Int c 0 v5 * (d4Int c v4.val v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5))) 0) =
      f4List.foldl (fun a4 d4 =>
        let v4 := x16 v3.val d4
        a4 + (d4Int c v3.val v4 * w4Int c v4 * w4Int c (x16 v1.val v4) * w4Int c (x16 v2.val v4)) *
          f4List.foldl (fun a5 d5 =>
            let v5 := x16 v4 d5
            a5 + d4Int c 0 v5 * (d4Int c v4 v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5))) 0) 0 :=
    fun v1 v2 v3 => sum_fin16_f4_foldl v3
      (fun v4 => (d4Int c v3.val v4 * w4Int c v4 * w4Int c (x16 v1.val v4) * w4Int c (x16 v2.val v4)) *
        f4List.foldl (fun a5 d5 =>
          let v5 := x16 v4 d5
          a5 + d4Int c 0 v5 * (d4Int c v4 v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5))) 0)
      (fun v4 hv4 => by rw [d4Int_zero_of_ne_f4 c v3 v4 hv4]; ring)
  simp_rw [h4]
  have h3 : ∀ v1 v2 : Fin 16,
      (∑ v3 : Fin 16, (d4Int c v2.val v3.val * w4Int c v3.val * w4Int c (x16 v1.val v3.val)) *
        f4List.foldl (fun a4 d4 =>
          let v4 := x16 v3.val d4
          a4 + (d4Int c v3.val v4 * w4Int c v4 * w4Int c (x16 v1.val v4) * w4Int c (x16 v2.val v4)) *
            f4List.foldl (fun a5 d5 =>
              let v5 := x16 v4 d5
              a5 + d4Int c 0 v5 * (d4Int c v4 v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5))) 0) 0) =
      f4List.foldl (fun a3 d3 =>
        let v3 := x16 v2.val d3
        a3 + (d4Int c v2.val v3 * w4Int c v3 * w4Int c (x16 v1.val v3)) *
          f4List.foldl (fun a4 d4 =>
            let v4 := x16 v3 d4
            a4 + (d4Int c v3 v4 * w4Int c v4 * w4Int c (x16 v1.val v4) * w4Int c (x16 v2.val v4)) *
              f4List.foldl (fun a5 d5 =>
                let v5 := x16 v4 d5
                a5 + d4Int c 0 v5 * (d4Int c v4 v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2.val v5) * w4Int c (x16 v3 v5))) 0) 0) 0 :=
    fun v1 v2 => sum_fin16_f4_foldl v2
      (fun v3 => (d4Int c v2.val v3 * w4Int c v3 * w4Int c (x16 v1.val v3)) *
        f4List.foldl (fun a4 d4 =>
          let v4 := x16 v3 d4
          a4 + (d4Int c v3 v4 * w4Int c v4 * w4Int c (x16 v1.val v4) * w4Int c (x16 v2.val v4)) *
            f4List.foldl (fun a5 d5 =>
              let v5 := x16 v4 d5
              a5 + d4Int c 0 v5 * (d4Int c v4 v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2.val v5) * w4Int c (x16 v3 v5))) 0) 0)
      (fun v3 hv3 => by rw [d4Int_zero_of_ne_f4 c v2 v3 hv3]; ring)
  simp_rw [h3]
  have h2 : ∀ v1 : Fin 16,
      (∑ v2 : Fin 16, (d4Int c v1.val v2.val * w4Int c v2.val) *
        f4List.foldl (fun a3 d3 =>
          let v3 := x16 v2.val d3
          a3 + (d4Int c v2.val v3 * w4Int c v3 * w4Int c (x16 v1.val v3)) *
            f4List.foldl (fun a4 d4 =>
              let v4 := x16 v3 d4
              a4 + (d4Int c v3 v4 * w4Int c v4 * w4Int c (x16 v1.val v4) * w4Int c (x16 v2.val v4)) *
                f4List.foldl (fun a5 d5 =>
                  let v5 := x16 v4 d5
                  a5 + d4Int c 0 v5 * (d4Int c v4 v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2.val v5) * w4Int c (x16 v3 v5))) 0) 0) 0) =
      f4List.foldl (fun a2 d2 =>
        let v2 := x16 v1.val d2
        a2 + (d4Int c v1.val v2 * w4Int c v2) *
          f4List.foldl (fun a3 d3 =>
            let v3 := x16 v2 d3
            a3 + (d4Int c v2 v3 * w4Int c v3 * w4Int c (x16 v1.val v3)) *
              f4List.foldl (fun a4 d4 =>
                let v4 := x16 v3 d4
                a4 + (d4Int c v3 v4 * w4Int c v4 * w4Int c (x16 v1.val v4) * w4Int c (x16 v2 v4)) *
                  f4List.foldl (fun a5 d5 =>
                    let v5 := x16 v4 d5
                    a5 + d4Int c 0 v5 * (d4Int c v4 v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2 v5) * w4Int c (x16 v3 v5))) 0) 0) 0) 0 :=
    fun v1 => sum_fin16_f4_foldl v1
      (fun v2 => (d4Int c v1.val v2 * w4Int c v2) *
        f4List.foldl (fun a3 d3 =>
          let v3 := x16 v2 d3
          a3 + (d4Int c v2 v3 * w4Int c v3 * w4Int c (x16 v1.val v3)) *
            f4List.foldl (fun a4 d4 =>
              let v4 := x16 v3 d4
              a4 + (d4Int c v3 v4 * w4Int c v4 * w4Int c (x16 v1.val v4) * w4Int c (x16 v2 v4)) *
                f4List.foldl (fun a5 d5 =>
                  let v5 := x16 v4 d5
                  a5 + d4Int c 0 v5 * (d4Int c v4 v5 * w4Int c (x16 v1.val v5) * w4Int c (x16 v2 v5) * w4Int c (x16 v3 v5))) 0) 0) 0)
      (fun v2 hv2 => by rw [d4Int_zero_of_ne_f4 c v1 v2 hv2]; ring)
  simp_rw [h2]
  unfold evalC6Int
  dsimp only
  simp_rw [if_beq_zero_add_mul, if_f4_add_d4_x16]
  exact sum_fin16_f4_foldl 0
    (fun v1 => d4Int c 0 v1 *
      f4List.foldl (fun a2 d2 =>
        let v2 := x16 v1 d2
        a2 + (d4Int c v1 v2 * w4Int c v2) *
          f4List.foldl (fun a3 d3 =>
            let v3 := x16 v2 d3
            a3 + (d4Int c v2 v3 * w4Int c v3 * w4Int c (x16 v1 v3)) *
              f4List.foldl (fun a4 d4 =>
                let v4 := x16 v3 d4
                a4 + (d4Int c v3 v4 * w4Int c v4 * w4Int c (x16 v1 v4) * w4Int c (x16 v2 v4)) *
                  f4List.foldl (fun a5 d5 =>
                    let v5 := x16 v4 d5
                    a5 + d4Int c 0 v5 * (d4Int c v4 v5 * w4Int c (x16 v1 v5) * w4Int c (x16 v2 v5) * w4Int c (x16 v3 v5))) 0) 0) 0) 0)
    (fun v1 hv1 => by
      have h0x : xor16 0 v1 = v1 := by revert v1; decide
      rw [h0x] at hv1
      rw [d4Int_zero_of_ne_f4_zero c v1 hv1]; ring)

-- ============================================================================
-- 4b. Exact Evaluation of `deltaTerm c canonK24`
-- ============================================================================

private lemma canonK24_sub_E_eq_iff (w : Fin 6 → Fin 8) :
    canonK24 ⊆ E_eq w ↔ ∀ i : Fin 6, w i = w 0 := by
  constructor
  · intro h i
    have hmem : ∀ a b : Fin 6, (a, b) ∈ canonK24 → w a = w b := fun a b hm =>
      (Finset.mem_filter.mp (h hm)).2
    have h02 : w 0 = w 2 := hmem 0 2 (by decide)
    have h03 : w 0 = w 3 := hmem 0 3 (by decide)
    have h04 : w 0 = w 4 := hmem 0 4 (by decide)
    have h05 : w 0 = w 5 := hmem 0 5 (by decide)
    have h12 : w 1 = w 2 := hmem 1 2 (by decide)
    fin_cases i <;> simp_all
  · intro h e he
    have heE : e ∈ edgeFinset 6 := maskToEdges_subset canonK24Mask he
    simp only [E_eq, Finset.mem_filter, heE, true_and]
    rw [h e.1, h e.2]

private lemma sum_fin16_eq_comm (v1 : Fin 16) (g : Fin 16 → Int)
    (hzero : ∀ x : Fin 16,
      (x ≠ 1 ∧ x ≠ 3 ∧ x ≠ 6 ∧ x ≠ 14) ∨
      (xor16 v1 x ≠ 1 ∧ xor16 v1 x ≠ 3 ∧ xor16 v1 x ≠ 6 ∧ xor16 v1 x ≠ 14) → g x = 0) :
    (∑ x : Fin 16, g x) =
    (f4List.filter fun x =>
      let dv := x16 v1.val x
      dv == 1 || dv == 3 || dv == 6 || dv == 14).foldl
      (fun acc x => acc + g ⟨x % 16, Nat.mod_lt _ (by decide)⟩) 0 := by
  rw [sum_fin16_eq_f4 0 g (fun x hx => by
    have h0x : xor16 0 x = x := by revert x; decide
    rw [h0x] at hx; exact hzero x (Or.inl hx))]
  have hz1 : xor16 0 1 = 1 := by decide
  have hz3 : xor16 0 3 = 3 := by decide
  have hz6 : xor16 0 6 = 6 := by decide
  have hz14 : xor16 0 14 = 14 := by decide
  rw [hz1, hz3, hz6, hz14]
  have hsub : ∀ (x : Fin 16),
      (if (x16 v1.val x.val == 1 || x16 v1.val x.val == 3 || x16 v1.val x.val == 6 || x16 v1.val x.val == 14) then g x else 0) = g x := by
    intro x
    by_cases h : (x16 v1.val x.val == 1 || x16 v1.val x.val == 3 || x16 v1.val x.val == 6 || x16 v1.val x.val == 14) = true
    · simp [h]
    · rw [ite_eq_right h]; symm
      apply hzero x; right
      rw [x16_eq_xor16] at h
      refine ⟨fun heq => h (by simp [heq]), fun heq => h (by simp [heq]),
              fun heq => h (by simp [heq]), fun heq => h (by simp [heq])⟩
  have hfilt : ∀ (l : List (Fin 16)) (acc : Int),
      (l.filter fun x =>
        let dv := x16 v1.val x.val
        dv == 1 || dv == 3 || dv == 6 || dv == 14).foldl (fun a x => a + g x) acc =
      l.foldl (fun a x => a + g x) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.filter_cons, List.foldl_cons]
      by_cases h : (x16 v1.val hd.val == 1 || x16 v1.val hd.val == 3 || x16 v1.val hd.val == 6 || x16 v1.val hd.val == 14) = true
      · rw [ite_eq_left h, List.foldl_cons]; exact ih _
      · rw [ite_eq_right h]
        have hg0 : g hd = 0 := by have := hsub hd; rw [ite_eq_right h] at this; exact this.symm
        rw [hg0, add_zero]; exact ih acc
  have h4eq :
      (f4List.filter fun x => let dv := x16 v1.val x; dv == 1 || dv == 3 || dv == 6 || dv == 14).foldl
        (fun acc x => acc + g ⟨x % 16, Nat.mod_lt _ (by decide)⟩) 0 =
      (([1, 3, 6, 14] : List (Fin 16)).filter fun x =>
        let dv := x16 v1.val x.val; dv == 1 || dv == 3 || dv == 6 || dv == 14).foldl (fun a x => a + g x) 0 := by
    have hv : ((1 : Fin 16).val = 1) ∧ ((3 : Fin 16).val = 3) ∧
              ((6 : Fin 16).val = 6) ∧ ((14 : Fin 16).val = 14) := by decide
    unfold f4List
    simp only [List.filter_cons, List.filter_nil, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    by_cases h1 : (x16 v1.val 1 == 1 || x16 v1.val 1 == 3 || x16 v1.val 1 == 6 || x16 v1.val 1 == 14) = true <;>
    by_cases h3 : (x16 v1.val 3 == 1 || x16 v1.val 3 == 3 || x16 v1.val 3 == 6 || x16 v1.val 3 == 14) = true <;>
    by_cases h6 : (x16 v1.val 6 == 1 || x16 v1.val 6 == 3 || x16 v1.val 6 == 6 || x16 v1.val 6 == 14) = true <;>
    by_cases h14 : (x16 v1.val 14 == 1 || x16 v1.val 14 == 3 || x16 v1.val 14 == 6 || x16 v1.val 14 == 14) = true <;>
    simp [h1, h3, h6, h14]
  rw [h4eq, hfilt]
  simp only [List.foldl_cons, List.foldl_nil, zero_add]

theorem deltaTerm_canonK24 (c : Bool) :
    deltaTerm c canonK24 =
      (8 * 16 / (113 : ℚ) ^ 15) * (evalK24Int c : ℚ) := by
  unfold deltaTerm
  have hconstW : ∀ t : Fin 8, E_nz (fun _ : Fin 6 => t) = ∅ ∧ E_eq (fun _ : Fin 6 => t) = edgeFinset 6 := by
    intro t; constructor <;> ext e <;> simp [E_nz, E_eq]
  have hsumW :
      (∑ w : Fin 6 → Fin 8,
        if canonK24 ⊆ E_eq w then
          (1 / (2 : ℚ) ^ (E_nz w).card) *
          ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
            ∑ v : Fin 6 → Fin 16,
              (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
              (∏ e ∈ canonK24, D4 c (v e.1) (v e.2)) *
              (∏ e ∈ E_eq w \ canonK24, Wbase4 c (xor16 (v e.1) (v e.2)))
        else 0) =
      8 * ∑ v : Fin 6 → Fin 16,
        (∏ e ∈ canonK24, D4 c (v e.1) (v e.2)) *
        (∏ e ∈ edgeFinset 6 \ canonK24, Wbase4 c (xor16 (v e.1) (v e.2))) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin 6 → Fin 8)).filter (fun w => canonK24 ⊆ E_eq w) =
        (Finset.univ : Finset (Fin 8)).image (fun t _ => t) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, canonK24_sub_E_eq_iff]
      constructor
      · intro h; exact ⟨w 0, funext fun i => (h i).symm⟩
      · rintro ⟨t, rfl⟩ i; rfl
    rw [hfilt, Finset.sum_image (fun t1 _ t2 _ h => congrFun h 0)]
    have hterm : ∀ t : Fin 8,
        (1 / (2 : ℚ) ^ (E_nz (fun _ : Fin 6 => t)).card) *
        (∑ S ∈ (E_nz (fun _ : Fin 6 => t)).powerset.filter (isCoker (fun _ : Fin 6 => t)),
          ∑ v : Fin 6 → Fin 16,
            (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
            (∏ e ∈ canonK24, D4 c (v e.1) (v e.2)) *
            (∏ e ∈ E_eq (fun _ : Fin 6 => t) \ canonK24, Wbase4 c (xor16 (v e.1) (v e.2)))) =
        ∑ v : Fin 6 → Fin 16,
          (∏ e ∈ canonK24, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ edgeFinset 6 \ canonK24, Wbase4 c (xor16 (v e.1) (v e.2))) := by
      intro t
      rw [(hconstW t).1, (hconstW t).2]
      have hcok : (∅ : Finset (Fin 6 × Fin 6)).powerset.filter (isCoker (fun _ : Fin 6 => t)) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro rfl i; rfl
      rw [hcok]; simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h8 : ((8 : Nat) : ℚ) = 8 := by norm_num
    rw [h8]
  rw [hsumW]
  have h16 := sum_v_fix_v0 c ∅ canonK24 (edgeFinset 6 \ canonK24) (maskToEdges_subset _) (by decide)
  simp only [Finset.prod_empty, one_mul] at h16
  rw [h16]
  have hlistK : canonK24 = {(0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5)} := by decide
  have hlistR : edgeFinset 6 \ canonK24 = {(0,1), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)} := by decide
  have hterm5 : ∀ v5 : Fin 5 → Fin 16,
      let v := consZero16 v5
      (∏ e ∈ canonK24, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ edgeFinset 6 \ canonK24, Wbase4 c (xor16 (v e.1) (v e.2))) =
      (1 / (113 : ℚ) ^ 15) *
      ((w4Int c (v5 0).val *
        (d4Int c 0 (v5 1).val * d4Int c (v5 0).val (v5 1).val *
         d4Int c 0 (v5 2).val * d4Int c (v5 0).val (v5 2).val *
         d4Int c 0 (v5 3).val * d4Int c (v5 0).val (v5 3).val *
         d4Int c 0 (v5 4).val * d4Int c (v5 0).val (v5 4).val *
         w4Int c (x16 (v5 1).val (v5 2).val) * w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 4).val) *
         w4Int c (x16 (v5 2).val (v5 3).val) * w4Int c (x16 (v5 2).val (v5 4).val) * w4Int c (x16 (v5 3).val (v5 4).val)) : Int) : ℚ) := by
    intro v5
    dsimp only
    rw [hlistR, hlistK]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton]
    have hc0 : consZero16 v5 0 = 0 := rfl
    have hc1 : consZero16 v5 1 = v5 0 := rfl
    have hc2 : consZero16 v5 2 = v5 1 := rfl
    have hc3 : consZero16 v5 3 = v5 2 := rfl
    have hc4 : consZero16 v5 4 = v5 3 := rfl
    have hc5 : consZero16 v5 5 = v5 4 := rfl
    have h0x : ∀ x : Fin 16, xor16 0 x = x := by decide
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, h0x, ← d4Int_cast, wbase4_eq_int, ← x16_eq_xor16, Fin.val_zero]
    unfold w4Int
    cases c <;> (simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring)
  simp_rw [hterm5, ← Finset.mul_sum]
  have hcoef : (8 : ℚ) * (16 * ((1 / (113 : ℚ) ^ 15) *
      ∑ v5 : Fin 5 → Fin 16,
        ((w4Int c (v5 0).val *
          (d4Int c 0 (v5 1).val * d4Int c (v5 0).val (v5 1).val *
           d4Int c 0 (v5 2).val * d4Int c (v5 0).val (v5 2).val *
           d4Int c 0 (v5 3).val * d4Int c (v5 0).val (v5 3).val *
           d4Int c 0 (v5 4).val * d4Int c (v5 0).val (v5 4).val *
           w4Int c (x16 (v5 1).val (v5 2).val) * w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 4).val) *
           w4Int c (x16 (v5 2).val (v5 3).val) * w4Int c (x16 (v5 2).val (v5 4).val) * w4Int c (x16 (v5 3).val (v5 4).val)) : Int) : ℚ))) =
      (8 * 16 / (113 : ℚ) ^ 15) *
      ((∑ v5 : Fin 5 → Fin 16,
        w4Int c (v5 0).val *
        (d4Int c 0 (v5 1).val * d4Int c (v5 0).val (v5 1).val *
         d4Int c 0 (v5 2).val * d4Int c (v5 0).val (v5 2).val *
         d4Int c 0 (v5 3).val * d4Int c (v5 0).val (v5 3).val *
         d4Int c 0 (v5 4).val * d4Int c (v5 0).val (v5 4).val *
         w4Int c (x16 (v5 1).val (v5 2).val) * w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 4).val) *
         w4Int c (x16 (v5 2).val (v5 3).val) * w4Int c (x16 (v5 2).val (v5 4).val) * w4Int c (x16 (v5 3).val (v5 4).val)) : Int) : ℚ) := by
    push_cast; ring
  rw [hcoef]
  congr 1
  norm_cast
  rw [sum_fin5_fin16 (fun v1 v2 v3 v4 v5 =>
      w4Int c v1.val *
      (d4Int c 0 v2.val * d4Int c v1.val v2.val *
       d4Int c 0 v3.val * d4Int c v1.val v3.val *
       d4Int c 0 v4.val * d4Int c v1.val v4.val *
       d4Int c 0 v5.val * d4Int c v1.val v5.val *
       w4Int c (x16 v2.val v3.val) * w4Int c (x16 v2.val v4.val) * w4Int c (x16 v2.val v5.val) *
       w4Int c (x16 v3.val v4.val) * w4Int c (x16 v3.val v5.val) * w4Int c (x16 v4.val v5.val)))]
  -- Factor p2..p4 out of inner sums, collapse v5..v2 via sum_fin16_eq_comm, then v1 via sum_fin16_eq_foldl!
  have hinner : ∀ v1 : Fin 16,
      (∑ v2 : Fin 16, ∑ v3 : Fin 16, ∑ v4 : Fin 16, ∑ v5 : Fin 16,
        w4Int c v1.val *
        (d4Int c 0 v2.val * d4Int c v1.val v2.val *
         d4Int c 0 v3.val * d4Int c v1.val v3.val *
         d4Int c 0 v4.val * d4Int c v1.val v4.val *
         d4Int c 0 v5.val * d4Int c v1.val v5.val *
         w4Int c (x16 v2.val v3.val) * w4Int c (x16 v2.val v4.val) * w4Int c (x16 v2.val v5.val) *
         w4Int c (x16 v3.val v4.val) * w4Int c (x16 v3.val v5.val) * w4Int c (x16 v4.val v5.val))) =
      w4Int c v1.val *
      ((f4List.filter fun x => let dv := x16 v1.val x; dv == 1 || dv == 3 || dv == 6 || dv == 14).foldl (fun a2 v2 =>
        a2 + (d4Int c 0 v2 * d4Int c v1.val v2) *
          (f4List.filter fun x => let dv := x16 v1.val x; dv == 1 || dv == 3 || dv == 6 || dv == 14).foldl (fun a3 v3 =>
            a3 + (d4Int c 0 v3 * d4Int c v1.val v3 * w4Int c (x16 v2 v3)) *
              (f4List.filter fun x => let dv := x16 v1.val x; dv == 1 || dv == 3 || dv == 6 || dv == 14).foldl (fun a4 v4 =>
                a4 + (d4Int c 0 v4 * d4Int c v1.val v4 * w4Int c (x16 v2 v4) * w4Int c (x16 v3 v4)) *
                  (f4List.filter fun x => let dv := x16 v1.val x; dv == 1 || dv == 3 || dv == 6 || dv == 14).foldl (fun a5 v5 =>
                    a5 + d4Int c 0 v5 * d4Int c v1.val v5 * w4Int c (x16 v2 v5) * w4Int c (x16 v3 v5) * w4Int c (x16 v4 v5)) 0) 0) 0) 0) := by
    intro v1
    have hrearr : ∀ v2 v3 v4 v5 : Fin 16,
        w4Int c v1.val *
        (d4Int c 0 v2.val * d4Int c v1.val v2.val *
         d4Int c 0 v3.val * d4Int c v1.val v3.val *
         d4Int c 0 v4.val * d4Int c v1.val v4.val *
         d4Int c 0 v5.val * d4Int c v1.val v5.val *
         w4Int c (x16 v2.val v3.val) * w4Int c (x16 v2.val v4.val) * w4Int c (x16 v2.val v5.val) *
         w4Int c (x16 v3.val v4.val) * w4Int c (x16 v3.val v5.val) * w4Int c (x16 v4.val v5.val)) =
        w4Int c v1.val *
        ((d4Int c 0 v2.val * d4Int c v1.val v2.val) *
        ((d4Int c 0 v3.val * d4Int c v1.val v3.val * w4Int c (x16 v2.val v3.val)) *
        ((d4Int c 0 v4.val * d4Int c v1.val v4.val * w4Int c (x16 v2.val v4.val) * w4Int c (x16 v3.val v4.val)) *
        (d4Int c 0 v5.val * d4Int c v1.val v5.val * w4Int c (x16 v2.val v5.val) * w4Int c (x16 v3.val v5.val) * w4Int c (x16 v4.val v5.val))))) := by
      intro _ _ _ _; ring
    simp_rw [hrearr, ← Finset.mul_sum]
    congr 1
    set comm := f4List.filter fun x => let dv := x16 v1.val x; dv == 1 || dv == 3 || dv == 6 || dv == 14
    have hcomm_sum : ∀ (f : Nat → Int),
        (∀ x : Fin 16,
          (x ≠ 1 ∧ x ≠ 3 ∧ x ≠ 6 ∧ x ≠ 14) ∨
          (xor16 v1 x ≠ 1 ∧ xor16 v1 x ≠ 3 ∧ xor16 v1 x ≠ 6 ∧ xor16 v1 x ≠ 14) → f x.val = 0) →
        (∑ x : Fin 16, f x.val) = comm.foldl (fun acc x => acc + f x) 0 := by
      intro f hz
      rw [sum_fin16_eq_comm v1 (fun x => f x.val) hz]
      have hmod : ∀ x ∈ comm, x % 16 = x := by
        intro x hx; have := (List.mem_filter.mp hx).1
        simp [f4List] at this; rcases this with rfl | rfl | rfl | rfl <;> rfl
      have hgen : ∀ (l : List Nat) (acc : Int), (∀ x ∈ l, x % 16 = x) →
          l.foldl (fun a x => a + f (x % 16)) acc = l.foldl (fun a x => a + f x) acc := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons hd tl ih =>
          intro acc hm; simp only [List.foldl_cons, hm hd (List.mem_cons_self ..)]
          exact ih _ (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      exact hgen comm 0 hmod
    have hz_d4 : ∀ x : Fin 16,
        (x ≠ 1 ∧ x ≠ 3 ∧ x ≠ 6 ∧ x ≠ 14) ∨
        (xor16 v1 x ≠ 1 ∧ xor16 v1 x ≠ 3 ∧ xor16 v1 x ≠ 6 ∧ xor16 v1 x ≠ 14) →
        d4Int c 0 x.val * d4Int c v1.val x.val = 0 := by
      intro x hx
      rcases hx with h0 | h1
      · rw [d4Int_zero_of_ne_f4_zero c x h0, zero_mul]
      · rw [d4Int_zero_of_ne_f4 c v1 x h1, mul_zero]
    have h5 : ∀ v2 v3 v4 : Fin 16,
        (∑ v5 : Fin 16, d4Int c 0 v5.val * d4Int c v1.val v5.val * w4Int c (x16 v2.val v5.val) * w4Int c (x16 v3.val v5.val) * w4Int c (x16 v4.val v5.val)) =
        comm.foldl (fun a5 v5 =>
          a5 + d4Int c 0 v5 * d4Int c v1.val v5 * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5) * w4Int c (x16 v4.val v5)) 0 :=
      fun v2 v3 v4 => hcomm_sum
        (fun v5 => d4Int c 0 v5 * d4Int c v1.val v5 * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5) * w4Int c (x16 v4.val v5))
        (fun v5 hv5 => by rw [hz_d4 v5 hv5]; ring)
    simp_rw [h5]
    have h4 : ∀ v2 v3 : Fin 16,
        (∑ v4 : Fin 16, (d4Int c 0 v4.val * d4Int c v1.val v4.val * w4Int c (x16 v2.val v4.val) * w4Int c (x16 v3.val v4.val)) *
          comm.foldl (fun a5 v5 =>
            a5 + d4Int c 0 v5 * d4Int c v1.val v5 * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5) * w4Int c (x16 v4.val v5)) 0) =
        comm.foldl (fun a4 v4 =>
          a4 + (d4Int c 0 v4 * d4Int c v1.val v4 * w4Int c (x16 v2.val v4) * w4Int c (x16 v3.val v4)) *
            comm.foldl (fun a5 v5 =>
              a5 + d4Int c 0 v5 * d4Int c v1.val v5 * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5) * w4Int c (x16 v4 v5)) 0) 0 :=
      fun v2 v3 => hcomm_sum
        (fun v4 => (d4Int c 0 v4 * d4Int c v1.val v4 * w4Int c (x16 v2.val v4) * w4Int c (x16 v3.val v4)) *
          comm.foldl (fun a5 v5 =>
            a5 + d4Int c 0 v5 * d4Int c v1.val v5 * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5) * w4Int c (x16 v4 v5)) 0)
        (fun v4 hv4 => by rw [hz_d4 v4 hv4]; ring)
    simp_rw [h4]
    have h3 : ∀ v2 : Fin 16,
        (∑ v3 : Fin 16, (d4Int c 0 v3.val * d4Int c v1.val v3.val * w4Int c (x16 v2.val v3.val)) *
          comm.foldl (fun a4 v4 =>
            a4 + (d4Int c 0 v4 * d4Int c v1.val v4 * w4Int c (x16 v2.val v4) * w4Int c (x16 v3.val v4)) *
              comm.foldl (fun a5 v5 =>
                a5 + d4Int c 0 v5 * d4Int c v1.val v5 * w4Int c (x16 v2.val v5) * w4Int c (x16 v3.val v5) * w4Int c (x16 v4 v5)) 0) 0) =
        comm.foldl (fun a3 v3 =>
          a3 + (d4Int c 0 v3 * d4Int c v1.val v3 * w4Int c (x16 v2.val v3)) *
            comm.foldl (fun a4 v4 =>
              a4 + (d4Int c 0 v4 * d4Int c v1.val v4 * w4Int c (x16 v2.val v4) * w4Int c (x16 v3 v4)) *
                comm.foldl (fun a5 v5 =>
                  a5 + d4Int c 0 v5 * d4Int c v1.val v5 * w4Int c (x16 v2.val v5) * w4Int c (x16 v3 v5) * w4Int c (x16 v4 v5)) 0) 0) 0 :=
      fun v2 => hcomm_sum
        (fun v3 => (d4Int c 0 v3 * d4Int c v1.val v3 * w4Int c (x16 v2.val v3)) *
          comm.foldl (fun a4 v4 =>
            a4 + (d4Int c 0 v4 * d4Int c v1.val v4 * w4Int c (x16 v2.val v4) * w4Int c (x16 v3 v4)) *
              comm.foldl (fun a5 v5 =>
                a5 + d4Int c 0 v5 * d4Int c v1.val v5 * w4Int c (x16 v2.val v5) * w4Int c (x16 v3 v5) * w4Int c (x16 v4 v5)) 0) 0)
        (fun v3 hv3 => by rw [hz_d4 v3 hv3]; ring)
    simp_rw [h3]
    exact hcomm_sum
      (fun v2 => (d4Int c 0 v2 * d4Int c v1.val v2) *
        comm.foldl (fun a3 v3 =>
          a3 + (d4Int c 0 v3 * d4Int c v1.val v3 * w4Int c (x16 v2 v3)) *
            comm.foldl (fun a4 v4 =>
              a4 + (d4Int c 0 v4 * d4Int c v1.val v4 * w4Int c (x16 v2 v4) * w4Int c (x16 v3 v4)) *
                comm.foldl (fun a5 v5 =>
                  a5 + d4Int c 0 v5 * d4Int c v1.val v5 * w4Int c (x16 v2 v5) * w4Int c (x16 v3 v5) * w4Int c (x16 v4 v5)) 0) 0) 0)
      (fun v2 hv2 => by rw [hz_d4 v2 hv2]; ring)
  simp_rw [hinner]
  rw [sum_fin16_eq_foldl]
  unfold evalK24Int
  dsimp only
  simp_rw [if_beq_zero_add_mul]

-- ============================================================================
-- 4c. Exact Evaluation of `deltaTerm c canonC4` via 4 (w4, w5) Orbits
-- ============================================================================

private lemma canonC4_sub_E_eq_iff (w : Fin 6 → Fin 8) :
    canonC4 ⊆ E_eq w ↔ w 0 = w 1 ∧ w 0 = w 2 ∧ w 0 = w 3 := by
  constructor
  · intro h
    have hmem : ∀ a b : Fin 6, (a, b) ∈ canonC4 → w a = w b := fun a b hm =>
      (Finset.mem_filter.mp (h hm)).2
    have h01 : w 0 = w 1 := hmem 0 1 (by decide)
    have h12 : w 1 = w 2 := hmem 1 2 (by decide)
    have h03 : w 0 = w 3 := hmem 0 3 (by decide)
    exact ⟨h01, h01.trans h12, h03⟩
  · rintro ⟨h01, h02, h03⟩ e he
    have heE : e ∈ edgeFinset 6 := maskToEdges_subset canonC4Mask he
    simp only [E_eq, Finset.mem_filter, heE, true_and]
    have hlist : canonC4 = {(0,1), (1,2), (2,3), (0,3)} := by decide
    rw [hlist] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact h01
    · exact h01.symm.trans h02
    · exact h02.symm.trans h03
    · exact h03

/-- `wC4 w4 w5` assigns `0` to `{0, 1, 2, 3}`, `w4` to `4`, and `w5` to `5`. -/
def wC4 (w4 w5 : Fin 8) : Fin 6 → Fin 8 :=
  fun i => match i.val with | 4 => w4 | 5 => w5 | _ => 0

def c4WInner (c : Bool) (w4 w5 : Fin 8) : ℚ :=
  let w := wC4 w4 w5
  (1 / (2 : ℚ) ^ (E_nz w).card) *
  ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
    ∑ v : Fin 6 → Fin 16,
      (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
      (∏ e ∈ canonC4, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ E_eq w \ canonC4, Wbase4 c (xor16 (v e.1) (v e.2)))

private lemma innerW_perm_eq (c : Bool) (σ : Equiv.Perm (Fin 6)) (w1 w2 : Fin 6 → Fin 8)
    (H : Finset (Fin 6 × Fin 6)) (hH : H ⊆ edgeFinset 6)
    (hw : w1 = w2 ∘ σ.symm) (hHfix : permEdges σ H = H) :
    (1 / (2 : ℚ) ^ (E_nz w1).card) *
      ∑ S ∈ (E_nz w1).powerset.filter (isCoker w1),
        ∑ v : Fin 6 → Fin 16,
          (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
          (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ E_eq w1 \ H, Wbase4 c (xor16 (v e.1) (v e.2))) =
    (1 / (2 : ℚ) ^ (E_nz w2).card) *
      ∑ S ∈ (E_nz w2).powerset.filter (isCoker w2),
        ∑ v : Fin 6 → Fin 16,
          (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
          (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ E_eq w2 \ H, Wbase4 c (xor16 (v e.1) (v e.2))) := by
  have hEnzSub : E_nz w2 ⊆ edgeFinset 6 := Finset.filter_subset _ _
  have hEqSub : E_eq w2 ⊆ edgeFinset 6 := Finset.filter_subset _ _
  rw [hw, ← permEdges_E_eq σ w2, ← permEdges_E_nz σ w2, permEdges_card σ hEnzSub]
  congr 1
  symm
  refine Finset.sum_nbij (fun S => permEdges σ S) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨Finset.image_subset_image hS.1, (isCoker_permEdges σ _ (Finset.Subset.trans hS.1 hEnzSub)).mpr hS.2⟩
  · intro S1 hS1 S2 hS2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS1 hS2
    have := congrArg (permEdges σ.symm) heq
    rwa [permEdges_inv σ (Finset.Subset.trans hS1.1 hEnzSub),
         permEdges_inv σ (Finset.Subset.trans hS2.1 hEnzSub)] at this
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
    have hTE : T ⊆ edgeFinset 6 := Finset.Subset.trans hT.1 (permEdges_subset_edgeFinset σ hEnzSub)
    have hTinv : permEdges σ (permEdges σ.symm T) = T := by
      have := permEdges_inv σ.symm hTE; rwa [Equiv.symm_symm] at this
    refine ⟨permEdges σ.symm T, ?_, hTinv⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    have hs : permEdges σ.symm T ⊆ E_nz w2 := by
      rw [← permEdges_inv σ hEnzSub]; exact Finset.image_subset_image hT.1
    exact ⟨hs, (isCoker_permEdges σ _ (Finset.Subset.trans hs hEnzSub)).mp (by rw [hTinv]; exact hT.2)⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    have hSE : S ⊆ edgeFinset 6 := Finset.Subset.trans hS.1 hEnzSub
    conv_rhs => rw [← hHfix, ← permEdges_sdiff σ hEqSub hH]
    exact (sum_v_permEdges c σ hSE hH (Finset.Subset.trans Finset.sdiff_subset hEqSub)).symm

private lemma c4WInner_swap45 (c : Bool) (w4 w5 : Fin 8) :
    c4WInner c w5 w4 = c4WInner c w4 w5 := by
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 4 5
  have hw : wC4 w5 w4 = wC4 w4 w5 ∘ σ.symm := by
    funext i; fin_cases i <;> simp [wC4, σ, Equiv.swap_apply_def]
  have hC4list : canonC4 = {(0,1), (1,2), (2,3), (0,3)} := by decide
  have hC4fix : permEdges σ canonC4 = canonC4 := by
    rw [hC4list]
    ext e
    simp only [permEdges, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    have h0 : σ 0 = 0 := by decide
    have h1 : σ 1 = 1 := by decide
    have h2 : σ 2 = 2 := by decide
    have h3 : σ 3 = 3 := by decide
    constructor
    · rintro ⟨e0, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [h0, h1, h2, h3, mkEdge]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(0,1), Or.inl rfl, by simp [h0, h1, mkEdge]⟩
      · exact ⟨(1,2), Or.inr (Or.inl rfl), by simp [h1, h2, mkEdge]⟩
      · exact ⟨(2,3), Or.inr (Or.inr (Or.inl rfl)), by simp [h2, h3, mkEdge]⟩
      · exact ⟨(0,3), Or.inr (Or.inr (Or.inr rfl)), by simp [h0, h3, mkEdge]⟩
  exact innerW_perm_eq c σ (wC4 w5 w4) (wC4 w4 w5) canonC4 (maskToEdges_subset canonC4Mask) hw hC4fix

private lemma c4WInner_linear (c : Bool) (L : Fin 8 → Fin 8)
    (hLin : ∀ a b, L (xor8 a b) = xor8 (L a) (L b))
    (hInj : Function.Injective L) (h0 : L 0 = 0) (w4 w5 : Fin 8) :
    c4WInner c (L w4) (L w5) = c4WInner c w4 w5 := by
  have hw : wC4 (L w4) (L w5) = L ∘ wC4 w4 w5 := by
    funext i; fin_cases i <;> simp [wC4, h0]
  unfold c4WInner
  dsimp only
  rw [hw, E_eq_linear L hInj, E_nz_linear L hInj]
  congr 2
  ext S; simp [isCoker_linear L hLin hInj h0]

def x8 (a b : Fin 8) : Fin 8 :=
  match a.val, b.val with
  | 0, _ => b | _, 0 => a
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 4 | 2, 7 => 5
  | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 5 | 3, 7 => 4
  | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 7 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, 7 => 3
  | 5, 1 => 4 | 5, 2 => 7 | 5, 3 => 6 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 3 | 5, 7 => 2
  | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, 7 => 1
  | 7, 1 => 6 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 3 | 7, 5 => 2 | 7, 6 => 1 | 7, 7 => 0
  | _, _ => 0

private lemma x8_eq_xor8 (a b : Fin 8) : x8 a b = xor8 a b := by revert a b; decide
private lemma x8_zero_left (a : Fin 8) : x8 0 a = a := by revert a; decide
private lemma x8_zero_right (a : Fin 8) : x8 a 0 = a := by revert a; decide
private lemma x8_self (a : Fin 8) : x8 a a = 0 := by revert a; decide
private lemma x8_comm (a b : Fin 8) : x8 a b = x8 b a := by revert a b; decide
private lemma x8_assoc (a b c : Fin 8) : x8 (x8 a b) c = x8 a (x8 b c) := by revert a b c; decide

def applyLin3 (abc : Fin 8 × Fin 8 × Fin 8) (x : Fin 8) : Fin 8 :=
  let (a, b, d) := abc
  match x.val with
  | 0 => 0
  | 1 => a
  | 2 => b
  | 3 => x8 a b
  | 4 => d
  | 5 => x8 a d
  | 6 => x8 b d
  | _ => x8 (x8 a b) d

def c4PairInfo (w4 w5 : Fin 8) : Nat × Bool × (Fin 8 × Fin 8 × Fin 8) × (Fin 8 × Fin 8 × Fin 8) :=
  match w4.val with
  | 0 => match w5.val with | 0 => (0, false, (1, 2, 4), (1, 2, 4)) | 1 => (1, false, (1, 2, 4), (1, 2, 4)) | 2 => (1, false, (2, 1, 4), (2, 1, 4)) | 3 => (1, false, (3, 1, 4), (2, 3, 4)) | 4 => (1, false, (4, 1, 2), (2, 4, 1)) | 5 => (1, false, (5, 1, 2), (2, 4, 3)) | 6 => (1, false, (6, 1, 2), (2, 4, 5)) | 7 => (1, false, (7, 1, 2), (2, 4, 7)) | _ => (0, false, (1, 2, 4), (1, 2, 4))
  | 1 => match w5.val with | 0 => (1, true, (1, 2, 4), (1, 2, 4)) | 1 => (2, false, (1, 2, 4), (1, 2, 4)) | 2 => (3, false, (1, 2, 4), (1, 2, 4)) | 3 => (3, false, (1, 3, 4), (1, 3, 4)) | 4 => (3, false, (1, 4, 2), (1, 4, 2)) | 5 => (3, false, (1, 5, 2), (1, 4, 3)) | 6 => (3, false, (1, 6, 2), (1, 4, 6)) | 7 => (3, false, (1, 7, 2), (1, 4, 7)) | _ => (0, false, (1, 2, 4), (1, 2, 4))
  | 2 => match w5.val with | 0 => (1, true, (2, 1, 4), (2, 1, 4)) | 1 => (3, false, (2, 1, 4), (2, 1, 4)) | 2 => (2, false, (2, 1, 4), (2, 1, 4)) | 3 => (3, false, (2, 3, 4), (3, 1, 4)) | 4 => (3, false, (2, 4, 1), (4, 1, 2)) | 5 => (3, false, (2, 5, 1), (4, 1, 6)) | 6 => (3, false, (2, 6, 1), (4, 1, 3)) | 7 => (3, false, (2, 7, 1), (4, 1, 7)) | _ => (0, false, (1, 2, 4), (1, 2, 4))
  | 3 => match w5.val with | 0 => (1, true, (3, 1, 4), (2, 3, 4)) | 1 => (3, false, (3, 1, 4), (2, 3, 4)) | 2 => (3, false, (3, 2, 4), (3, 2, 4)) | 3 => (2, false, (3, 1, 4), (2, 3, 4)) | 4 => (3, false, (3, 4, 1), (4, 5, 2)) | 5 => (3, false, (3, 5, 1), (4, 5, 6)) | 6 => (3, false, (3, 6, 1), (4, 5, 7)) | 7 => (3, false, (3, 7, 1), (4, 5, 3)) | _ => (0, false, (1, 2, 4), (1, 2, 4))
  | 4 => match w5.val with | 0 => (1, true, (4, 1, 2), (2, 4, 1)) | 1 => (3, false, (4, 1, 2), (2, 4, 1)) | 2 => (3, false, (4, 2, 1), (4, 2, 1)) | 3 => (3, false, (4, 3, 1), (4, 6, 1)) | 4 => (2, false, (4, 1, 2), (2, 4, 1)) | 5 => (3, false, (4, 5, 2), (3, 4, 1)) | 6 => (3, false, (4, 6, 1), (4, 3, 1)) | 7 => (3, false, (4, 7, 1), (4, 7, 1)) | _ => (0, false, (1, 2, 4), (1, 2, 4))
  | 5 => match w5.val with | 0 => (1, true, (5, 1, 2), (2, 4, 3)) | 1 => (3, false, (5, 1, 2), (2, 4, 3)) | 2 => (3, false, (5, 2, 1), (4, 2, 5)) | 3 => (3, false, (5, 3, 1), (4, 6, 5)) | 4 => (3, false, (5, 4, 2), (3, 4, 2)) | 5 => (2, false, (5, 1, 2), (2, 4, 3)) | 6 => (3, false, (5, 6, 1), (4, 7, 5)) | 7 => (3, false, (5, 7, 1), (4, 3, 5)) | _ => (0, false, (1, 2, 4), (1, 2, 4))
  | 6 => match w5.val with | 0 => (1, true, (6, 1, 2), (2, 4, 5)) | 1 => (3, false, (6, 1, 2), (2, 4, 5)) | 2 => (3, false, (6, 2, 1), (4, 2, 3)) | 3 => (3, false, (6, 3, 1), (4, 6, 7)) | 4 => (3, false, (6, 4, 1), (4, 3, 2)) | 5 => (3, false, (6, 5, 1), (4, 7, 6)) | 6 => (2, false, (6, 1, 2), (2, 4, 5)) | 7 => (3, false, (6, 7, 2), (3, 4, 5)) | _ => (0, false, (1, 2, 4), (1, 2, 4))
  | 7 => match w5.val with | 0 => (1, true, (7, 1, 2), (2, 4, 7)) | 1 => (3, false, (7, 1, 2), (2, 4, 7)) | 2 => (3, false, (7, 2, 1), (4, 2, 7)) | 3 => (3, false, (7, 3, 1), (4, 6, 3)) | 4 => (3, false, (7, 4, 1), (4, 7, 2)) | 5 => (3, false, (7, 5, 1), (4, 3, 6)) | 6 => (3, false, (7, 6, 2), (3, 4, 6)) | 7 => (2, false, (7, 1, 2), (2, 4, 7)) | _ => (0, false, (1, 2, 4), (1, 2, 4))
  | _ => (0, false, (1, 2, 4), (1, 2, 4))

def c4RepPair (k : Nat) : Fin 8 × Fin 8 :=
  match k with
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 1) | _ => (1, 2)

private lemma applyLin3_zero (abc : Fin 8 × Fin 8 × Fin 8) : applyLin3 abc 0 = 0 := by
  rcases abc with ⟨a, b, d⟩; rfl

private lemma applyLin3_linear (abc : Fin 8 × Fin 8 × Fin 8) (x y : Fin 8) :
    applyLin3 abc (xor8 x y) = xor8 (applyLin3 abc x) (applyLin3 abc y) := by
  rcases abc with ⟨a, b, d⟩
  have hbits : ∀ z : Fin 8,
      applyLin3 (a, b, d) z =
        x8 (x8 (if (z.val &&& 1) != 0 then a else 0)
               (if (z.val &&& 2) != 0 then b else 0))
           (if (z.val &&& 4) != 0 then d else 0) := by
    intro z; fin_cases z <;> simp [applyLin3, x8_zero_left, x8_zero_right]
  have hxy : ((xor8 x y).val &&& 1 != 0) = (((x.val &&& 1) != 0) ^^ ((y.val &&& 1) != 0)) ∧
             ((xor8 x y).val &&& 2 != 0) = (((x.val &&& 2) != 0) ^^ ((y.val &&& 2) != 0)) ∧
             ((xor8 x y).val &&& 4 != 0) = (((x.val &&& 4) != 0) ^^ ((y.val &&& 4) != 0)) := by
    revert x y; decide
  have hif : ∀ (p q : Bool) (u : Fin 8),
      (if p ^^ q then u else 0) = x8 (if p then u else 0) (if q then u else 0) := by
    intro p q u; cases p <;> cases q <;> simp [x8_self, x8_zero_left, x8_zero_right]
  have hrearr : ∀ u1 u2 u3 v1 v2 v3 : Fin 8,
      x8 (x8 (x8 u1 v1) (x8 u2 v2)) (x8 u3 v3) = x8 (x8 (x8 u1 u2) u3) (x8 (x8 v1 v2) v3) := by
    intro u1 u2 u3 v1 v2 v3
    have h4 : ∀ p q r s : Fin 8, x8 (x8 p q) (x8 r s) = x8 (x8 p r) (x8 q s) := by
      intro p q r s
      rw [x8_assoc, x8_assoc, ← x8_assoc q r s, x8_comm q r, x8_assoc r q s]
    rw [h4 u1 v1 u2 v2, h4 (x8 u1 u2) (x8 v1 v2) u3 v3]
  rw [← x8_eq_xor8 (applyLin3 (a, b, d) x), hbits, hbits, hbits, hxy.1, hxy.2.1, hxy.2.2,
      hif, hif, hif, hrearr]

def checkC4PairInfoB : Bool :=
  (List.finRange 8).all fun w4 =>
    (List.finRange 8).all fun w5 =>
      let (orb, sw, M, N) := c4PairInfo w4 w5
      let (r4, r5) := c4RepPair orb
      (List.finRange 8).all (fun x => applyLin3 N (applyLin3 M x) == x) &&
      ((if sw then (applyLin3 M r5, applyLin3 M r4) else (applyLin3 M r4, applyLin3 M r5)) == (w4, w5))

private lemma checkC4PairInfoB_eq : checkC4PairInfoB = true := by decide

private lemma c4PairInfo_spec :
    ∀ w4 w5 : Fin 8,
      let (orb, sw, M, N) := c4PairInfo w4 w5
      let (r4, r5) := c4RepPair orb
      (∀ x : Fin 8, applyLin3 N (applyLin3 M x) = x) ∧
      (∀ x y : Fin 8, applyLin3 M (xor8 x y) = xor8 (applyLin3 M x) (applyLin3 M y)) ∧
      applyLin3 M 0 = 0 ∧
      (if sw then (applyLin3 M r5, applyLin3 M r4) else (applyLin3 M r4, applyLin3 M r5)) = (w4, w5) := by
  intro w4 w5
  have h1 := List.all_eq_true.mp checkC4PairInfoB_eq w4 (List.mem_finRange w4)
  have h2 := List.all_eq_true.mp h1 w5 (List.mem_finRange w5)
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq] at h2
  exact ⟨h2.1, applyLin3_linear _, applyLin3_zero _, h2.2⟩

private lemma c4WInner_eq_rep (c : Bool) (w4 w5 : Fin 8) :
    c4WInner c w4 w5 = c4WInner c (c4RepPair (c4PairInfo w4 w5).1).1 (c4RepPair (c4PairInfo w4 w5).1).2 := by
  have hspec := c4PairInfo_spec w4 w5
  generalize c4PairInfo w4 w5 = info at hspec ⊢
  rcases info with ⟨orb, sw, M, N⟩
  dsimp only at hspec ⊢
  rcases hspec with ⟨hinv, hlin, h0, hmap⟩
  have hinj : Function.Injective (applyLin3 M) := fun x y h => by
    have := congrArg (applyLin3 N) h
    rwa [hinv, hinv] at this
  cases sw
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmap
    have hw4 : w4 = applyLin3 M (c4RepPair orb).1 := (congrArg Prod.fst hmap).symm
    have hw5 : w5 = applyLin3 M (c4RepPair orb).2 := (congrArg Prod.snd hmap).symm
    rw [hw4, hw5]
    exact c4WInner_linear c (applyLin3 M) hlin hinj h0 _ _
  · simp only [↓reduceIte] at hmap
    have hw4 : w4 = applyLin3 M (c4RepPair orb).2 := (congrArg Prod.fst hmap).symm
    have hw5 : w5 = applyLin3 M (c4RepPair orb).1 := (congrArg Prod.snd hmap).symm
    rw [hw4, hw5, c4WInner_swap45]
    exact c4WInner_linear c (applyLin3 M) hlin hinj h0 _ _

def fin8Pairs : List (Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun a => (List.finRange 8).map fun b => (a, b)

private lemma card_filter_fin8_pair (p : Fin 8 × Fin 8 → Bool) :
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun x => p x = true)).card =
    fin8Pairs.countP p := by
  have hnd : fin8Pairs.Nodup := by
    unfold fin8Pairs
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (List.nodup_finRange 8).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 8)).imp fun {a b} hab x hx1 hx2 => by
      rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  have huniv : (Finset.univ : Finset (Fin 8 × Fin 8)) = fin8Pairs.toFinset := by
    ext ⟨a, b⟩
    simp only [Finset.mem_univ, List.mem_toFinset, fin8Pairs, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and, true_iff]
    exact ⟨a, b, rfl⟩
  rw [huniv, ← List.toFinset_filter, List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]

private lemma c4PairInfo_orb_lt4 (a b : Fin 8) : (c4PairInfo a b).1 ∈ ({0, 1, 2, 3} : Finset Nat) := by
  have hB : fin8Pairs.all (fun p => decide ((c4PairInfo p.1 p.2).1 < 4)) = true := by decide
  have hmem : (a, b) ∈ fin8Pairs := by
    simp only [fin8Pairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨a, b, rfl⟩
  have hlt : (c4PairInfo a b).1 < 4 := of_decide_eq_true (List.all_eq_true.mp hB (a, b) hmem)
  rcases (show (c4PairInfo a b).1 = 0 ∨ (c4PairInfo a b).1 = 1 ∨ (c4PairInfo a b).1 = 2 ∨ (c4PairInfo a b).1 = 3 by omega) with h | h | h | h <;>
    simp [h]

private lemma deltaTerm_canonC4_eq_4orbits (c : Bool) :
    deltaTerm c canonC4 =
      8 * (c4WInner c 0 0 + 14 * c4WInner c 0 1 + 7 * c4WInner c 1 1 + 42 * c4WInner c 1 2) := by
  unfold deltaTerm
  rw [← Finset.sum_filter]
  -- Biject {w | canonC4 ⊆ E_eq w} with Fin 8 × Fin 8 × Fin 8 via (w0, w4 ⊕ w0, w5 ⊕ w0)
  let mkW : Fin 8 × Fin 8 × Fin 8 → (Fin 6 → Fin 8) := fun p i => xor8 (wC4 p.2.1 p.2.2 i) p.1
  have hfilt : (Finset.univ : Finset (Fin 6 → Fin 8)).filter (fun w => canonC4 ⊆ E_eq w) =
      (Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8)).image mkW := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, canonC4_sub_E_eq_iff]
    have h0x : ∀ x : Fin 8, xor8 0 x = x := by decide
    have hxx : ∀ a b : Fin 8, xor8 (xor8 a b) b = a := by decide
    constructor
    · rintro ⟨h01, h02, h03⟩
      refine ⟨(w 0, xor8 (w 4) (w 0), xor8 (w 5) (w 0)), ?_⟩
      funext i; fin_cases i
      · simp [mkW, wC4, h0x]
      · simp [mkW, wC4, h0x, h01]
      · simp [mkW, wC4, h0x, h02]
      · simp [mkW, wC4, h0x, h03]
      · simp [mkW, wC4, hxx]
      · simp [mkW, wC4, hxx]
    · rintro ⟨⟨w0, w4, w5⟩, rfl⟩
      simp [mkW, wC4]
  have hinj : Set.InjOn mkW (Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8)) := by
    intro p1 _ p2 _ h
    have h0x : ∀ x : Fin 8, xor8 0 x = x := by decide
    have hxx : ∀ a b : Fin 8, xor8 (xor8 a b) b = a := by decide
    have hf0 := congrFun h 0
    have hf4 := congrFun h 4
    have hf5 := congrFun h 5
    simp only [mkW, wC4, h0x] at hf0 hf4 hf5
    have h1 : p1.1 = p2.1 := hf0
    rw [h1] at hf4 hf5
    have h4 : p1.2.1 = p2.2.1 := by have := congrArg (fun x => xor8 x p2.1) hf4; simpa [hxx] using this
    have h5 : p1.2.2 = p2.2.2 := by have := congrArg (fun x => xor8 x p2.1) hf5; simpa [hxx] using this
    exact Prod.ext h1 (Prod.ext h4 h5)
  rw [hfilt, Finset.sum_image hinj]
  have htrans : ∀ p : Fin 8 × Fin 8 × Fin 8,
      (1 / (2 : ℚ) ^ (E_nz (mkW p)).card) *
      (∑ S ∈ (E_nz (mkW p)).powerset.filter (isCoker (mkW p)),
        ∑ v : Fin 6 → Fin 16,
          (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
          (∏ e ∈ canonC4, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ E_eq (mkW p) \ canonC4, Wbase4 c (xor16 (v e.1) (v e.2)))) =
      c4WInner c p.2.1 p.2.2 := by
    rintro ⟨w0, w4, w5⟩
    unfold c4WInner mkW
    dsimp only
    rw [E_eq_translate, E_nz_translate]
    congr 2; ext S; simp [isCoker_translate]
  simp_rw [htrans, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((8 : Nat) : ℚ) = 8 := by norm_num
  rw [hcast]
  congr 1
  rw [← Fintype.sum_prod_type']
  have hrep : (∑ p : Fin 8 × Fin 8, c4WInner c p.1 p.2) =
      ∑ p : Fin 8 × Fin 8, c4WInner c (c4RepPair (c4PairInfo p.1 p.2).1).1 (c4RepPair (c4PairInfo p.1 p.2).1).2 :=
    Finset.sum_congr rfl fun p _ => c4WInner_eq_rep c p.1 p.2
  rw [hrep]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin 8 × Fin 8 => (c4PairInfo p.1 p.2).1)
        (t := ({0, 1, 2, 3} : Finset Nat)) (fun p _ => c4PairInfo_orb_lt4 p.1 p.2)]
  have hcard_k : ∀ k : Nat,
      ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => (c4PairInfo p.1 p.2).1 = k).card =
      fin8Pairs.countP (fun p => (c4PairInfo p.1 p.2).1 == k) := by
    intro k
    have heq : ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => (c4PairInfo p.1 p.2).1 = k) =
        ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => ((c4PairInfo p.1 p.2).1 == k) = true) := by
      ext p; simp [beq_iff_eq]
    rw [heq]; exact card_filter_fin8_pair (fun p => (c4PairInfo p.1 p.2).1 == k)
  have hc0 : fin8Pairs.countP (fun p => (c4PairInfo p.1 p.2).1 == 0) = 1 := by decide
  have hc1 : fin8Pairs.countP (fun p => (c4PairInfo p.1 p.2).1 == 1) = 14 := by decide
  have hc2 : fin8Pairs.countP (fun p => (c4PairInfo p.1 p.2).1 == 2) = 7 := by decide
  have hc3 : fin8Pairs.countP (fun p => (c4PairInfo p.1 p.2).1 == 3) = 42 := by decide
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hf0 : ∀ k ∈ ({0, 1, 2, 3} : Finset Nat),
      (∑ p ∈ (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => (c4PairInfo p.1 p.2).1 = k),
        c4WInner c (c4RepPair (c4PairInfo p.1 p.2).1).1 (c4RepPair (c4PairInfo p.1 p.2).1).2) =
      (((Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => (c4PairInfo p.1 p.2).1 = k)).card : ℚ) *
        c4WInner c (c4RepPair k).1 (c4RepPair k).2 := by
    intro k _
    have hc : ∀ p ∈ (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => (c4PairInfo p.1 p.2).1 = k),
        c4WInner c (c4RepPair (c4PairInfo p.1 p.2).1).1 (c4RepPair (c4PairInfo p.1 p.2).1).2 =
        c4WInner c (c4RepPair k).1 (c4RepPair k).2 := fun p hp => by
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  rw [hf0 0 (by decide), hf0 1 (by decide), hf0 2 (by decide), hf0 3 (by decide)]
  rw [hcard_k 0, hcard_k 1, hcard_k 2, hcard_k 3, hc0, hc1, hc2, hc3]
  simp only [c4RepPair]
  push_cast
  ring

-- Algebraic cokernel helpers (zero `2^9` powerset `decide`!)
private lemma fold_xor8_subset_incident (w : Fin 6 → Fin 8) (S I : Finset (Fin 6 × Fin 6)) (i : Fin 6)
    (hI : ∀ e ∈ S, e ∉ I → ¬(e.1 = i ∨ e.2 = i)) :
    xiW w S i = (S ∩ I).fold xor8 0 (fun e => if e.1 = i ∨ e.2 = i then xor8 (w e.1) (w e.2) else 0) := by
  unfold xiW
  have hpart : S = (S ∩ I) ∪ (S \ I) := by ext x; by_cases hx : x ∈ I <;> simp [hx]
  have hdisj : Disjoint (S ∩ I) (S \ I) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  conv_lhs => rw [hpart]
  rw [fold_xor8_disjoint_union (S ∩ I) (S \ I) _ hdisj]
  have hz : (S \ I).fold xor8 0 (fun e => if e.1 = i ∨ e.2 = i then xor8 (w e.1) (w e.2) else 0) = 0 := by
    have h0 : (S \ I).fold xor8 0 (fun _ => (0 : Fin 8)) = 0 := by
      induction (S \ I) using Finset.induction_on with
      | empty => rfl
      | @insert x s hx ih => rw [Finset.fold_insert hx, ih]; rfl
    exact (Finset.fold_congr fun e he =>
      ite_eq_right (hI e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2)).trans h0
  rw [hz]
  have hx0 : ∀ x : Fin 8, xor8 x 0 = x := by decide
  exact hx0 _

private lemma inter_singleton_of_mem {α : Type*} [DecidableEq α] {S : Finset α} {a : α} (h : a ∈ S) :
    S ∩ {a} = {a} := by
  ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
  exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ h, hx⟩⟩

private lemma inter_pair_cases {α : Type*} [DecidableEq α] (S : Finset α) (a b : α) :
    S ∩ {a, b} =
    if a ∈ S then (if b ∈ S then {a, b} else {a}) else (if b ∈ S then {b} else ∅) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp only [ha, hb, ↓reduceIte]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h.elim (· ▸ ha) (· ▸ hb), h⟩⟩
  · simp only [ha, hb, ↓reduceIte]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.2.elim id (fun hx => absurd (hx ▸ h.1) hb), fun hx => ⟨hx ▸ ha, Or.inl hx⟩⟩
  · simp only [ha, hb, ↓reduceIte]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.2.elim (fun hx => absurd (hx ▸ h.1) ha) id, fun hx => ⟨hx ▸ hb, Or.inr hx⟩⟩
  · simp only [ha, hb, ↓reduceIte]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨hxS, rfl | rfl⟩; exact ha hxS; exact hb hxS

private lemma coker_wC4_01 :
    (E_nz (wC4 0 1)).powerset.filter (isCoker (wC4 0 1)) = {∅} := by
  have hEnz : E_nz (wC4 0 1) = {(0,5), (1,5), (2,5), (3,5), (4,5)} := by decide
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · rintro ⟨hSub, hC⟩
    rw [hEnz] at hSub
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e heS
    have he := hSub heS
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    have hkill : ∀ i : Fin 6, i ≠ 5 → (i, 5) ∉ S := by
      intro i hi hm
      have hxi := fold_xor8_subset_incident (wC4 0 1) S {(i, 5)} i (fun e0 he0 hne => by
        have hmem := hSub he0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hne
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          (rintro (rfl | rfl) <;> first | exact hne rfl | exact hi rfl))
      rw [inter_singleton_of_mem hm] at hxi
      have h1 := hC i
      rw [hxi] at h1
      fin_cases i
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact hi rfl
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hkill 0 (by decide) heS
    · exact hkill 1 (by decide) heS
    · exact hkill 2 (by decide) heS
    · exact hkill 3 (by decide) heS
    · exact hkill 4 (by decide) heS
  · rintro rfl; exact ⟨Finset.empty_subset _, fun _ => rfl⟩

def coker11Masks : List Nat := [0, 408, 3096, 12312, 3456, 12672, 15360, 15768]

def maskCoker11Bits (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 24 else 0) ||| (if b1 then 384 else 0) ||| (if b2 then 3072 else 0) ||| (if b3 then 12288 else 0)

private lemma coker_wC4_11 :
    (E_nz (wC4 1 1)).powerset.filter (isCoker (wC4 1 1)) =
      (coker11Masks.map maskToEdges).toFinset := by
  have hEnz : E_nz (wC4 1 1) = {(0,4), (0,5), (1,4), (1,5), (2,4), (2,5), (3,4), (3,5)} := by decide
  have hrev : ∀ m ∈ coker11Masks, maskToEdges m ⊆ E_nz (wC4 1 1) ∧ isCoker (wC4 1 1) (maskToEdges m) := by decide
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hSub, hC⟩
    rw [hEnz] at hSub
    have hiff : ∀ i : Fin 6, i.val < 4 → ((i, 4) ∈ S ↔ (i, 5) ∈ S) := by
      intro i hi
      have hxi := fold_xor8_subset_incident (wC4 1 1) S {(i, 4), (i, 5)} i (fun e0 he0 hne => by
        have hmem := hSub he0
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem hne
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rintro (rfl | rfl) <;> first | exact hne.1 rfl | exact hne.2 rfl | (simp at hi)))
      rw [inter_pair_cases] at hxi
      have h1 := hC i
      rw [hxi] at h1
      by_cases h4 : (i, 4) ∈ S <;> by_cases h5 : (i, 5) ∈ S
      · simp [h4, h5]
      · simp only [h4, h5, ↓reduceIte] at h1
        exfalso; fin_cases i <;> first | exact absurd h1 (by decide) | (simp at hi)
      · simp only [h4, h5, ↓reduceIte] at h1
        exfalso; fin_cases i <;> first | exact absurd h1 (by decide) | (simp at hi)
      · simp [h4, h5]
    let b0 := decide ((0, 4) ∈ S)
    let b1 := decide ((1, 4) ∈ S)
    let b2 := decide ((2, 4) ∈ S)
    let b3 := decide ((3, 4) ∈ S)
    have hSeq : S = maskToEdges (maskCoker11Bits b0 b1 b2 b3) := by
      have hbits : ∀ (b0 b1 b2 b3 : Bool),
          maskToEdges (maskCoker11Bits b0 b1 b2 b3) =
          (if b0 then {(0,4), (0,5)} else ∅) ∪ (if b1 then {(1,4), (1,5)} else ∅) ∪
          (if b2 then {(2,4), (2,5)} else ∅) ∪ (if b3 then {(3,4), (3,5)} else ∅) := by decide
      rw [hbits]
      ext e
      simp only [Finset.mem_union]
      have h0 := hiff 0 (by decide); have h1 := hiff 1 (by decide)
      have h2 := hiff 2 (by decide); have h3 := hiff 3 (by decide)
      constructor
      · intro heS
        have he := hSub heS
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; left; left; simp [b0, heS]
        · left; left; left; simp [b0, h0.mpr heS]
        · left; left; right; simp [b1, heS]
        · left; left; right; simp [b1, h1.mpr heS]
        · left; right; simp [b2, heS]
        · left; right; simp [b2, h2.mpr heS]
        · right; simp [b3, heS]
        · right; simp [b3, h3.mpr heS]
      · rintro (((he | he) | he) | he)
        · by_cases hb : (0, 4) ∈ S
          · simp only [b0, hb, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl; exact hb; exact h0.mp hb
          · simp [b0, hb] at he
        · by_cases hb : (1, 4) ∈ S
          · simp only [b1, hb, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl; exact hb; exact h1.mp hb
          · simp [b1, hb] at he
        · by_cases hb : (2, 4) ∈ S
          · simp only [b2, hb, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl; exact hb; exact h2.mp hb
          · simp [b2, hb] at he
        · by_cases hb : (3, 4) ∈ S
          · simp only [b3, hb, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl; exact hb; exact h3.mp hb
          · simp [b3, hb] at he
    have h16 : ∀ c0 c1 c2 c3 : Bool,
        isCoker (wC4 1 1) (maskToEdges (maskCoker11Bits c0 c1 c2 c3)) →
        maskCoker11Bits c0 c1 c2 c3 ∈ coker11Masks := by decide
    rw [hSeq] at hC
    exact ⟨maskCoker11Bits b0 b1 b2 b3, h16 b0 b1 b2 b3 hC, hSeq.symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact hrev m hm

private lemma coker_wC4_12 :
    (E_nz (wC4 1 2)).powerset.filter (isCoker (wC4 1 2)) = {∅} := by
  have hEnz : E_nz (wC4 1 2) = {(0,4), (0,5), (1,4), (1,5), (2,4), (2,5), (3,4), (3,5), (4,5)} := by decide
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · rintro ⟨hSub, hC⟩
    rw [hEnz] at hSub
    have hkill03 : ∀ i : Fin 6, i.val < 4 → (i, 4) ∉ S ∧ (i, 5) ∉ S := by
      intro i hi
      have hxi := fold_xor8_subset_incident (wC4 1 2) S {(i, 4), (i, 5)} i (fun e0 he0 hne => by
        have hmem := hSub he0
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem hne
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rintro (rfl | rfl) <;> first | exact hne.1 rfl | exact hne.2 rfl | (simp at hi)))
      rw [inter_pair_cases] at hxi
      have h1 := hC i
      rw [hxi] at h1
      by_cases h4 : (i, 4) ∈ S <;> by_cases h5 : (i, 5) ∈ S
      · simp only [h4, h5, ↓reduceIte] at h1
        exfalso; fin_cases i <;> exact absurd h1 (by decide)
      · simp only [h4, h5, ↓reduceIte] at h1
        exfalso; fin_cases i <;> first | exact absurd h1 (by decide) | (simp at hi)
      · simp only [h4, h5, ↓reduceIte] at h1
        exfalso; fin_cases i <;> first | exact absurd h1 (by decide) | (simp at hi)
      · exact ⟨h4, h5⟩
    have hkill45 : (4, 5) ∉ S := by
      intro hm
      have hxi := fold_xor8_subset_incident (wC4 1 2) S {(4, 5)} 4 (fun e0 he0 hne => by
        have hmem := hSub he0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hne
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd he0 (hkill03 0 (by decide)).1
        · exact absurd he0 (hkill03 0 (by decide)).2
        · exact absurd he0 (hkill03 1 (by decide)).1
        · exact absurd he0 (hkill03 1 (by decide)).2
        · exact absurd he0 (hkill03 2 (by decide)).1
        · exact absurd he0 (hkill03 2 (by decide)).2
        · exact absurd he0 (hkill03 3 (by decide)).1
        · exact absurd he0 (hkill03 3 (by decide)).2
        · exact absurd rfl hne)
      rw [inter_singleton_of_mem hm] at hxi
      have h1 := hC 4
      rw [hxi] at h1
      exact absurd h1 (by decide)
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e heS
    have he := hSub heS
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hkill03 0 (by decide)).1 heS
    · exact (hkill03 0 (by decide)).2 heS
    · exact (hkill03 1 (by decide)).1 heS
    · exact (hkill03 1 (by decide)).2 heS
    · exact (hkill03 2 (by decide)).1 heS
    · exact (hkill03 2 (by decide)).2 heS
    · exact (hkill03 3 (by decide)).1 heS
    · exact (hkill03 3 (by decide)).2 heS
    · exact hkill45 heS
  · rintro rfl; exact ⟨Finset.empty_subset _, fun _ => rfl⟩

-- Now prove the 4 exact orbit evaluations: (0,0), (0,1), (1,1), (1,2)!

private lemma c4WInner_00 (c : Bool) :
    c4WInner c 0 0 = (16 / (113 : ℚ) ^ 15) * (evalC4_00 c : ℚ) := by
  unfold c4WInner; dsimp only
  have hnz : E_nz (wC4 0 0) = ∅ := by decide
  have heq : E_eq (wC4 0 0) \ canonC4 = {(0,2), (1,3), (0,4), (1,4), (2,4), (3,4), (0,5), (1,5), (2,5), (3,5), (4,5)} := by decide
  have hcok : (E_nz (wC4 0 0)).powerset.filter (isCoker (wC4 0 0)) = {∅} := by decide
  rw [hcok, hnz, heq]
  simp only [Finset.card_empty, pow_zero, div_one, one_mul, Finset.sum_singleton, Finset.prod_empty]
  have h16 := sum_v_fix_v0 c ∅ canonC4 {(0,2), (1,3), (0,4), (1,4), (2,4), (3,4), (0,5), (1,5), (2,5), (3,5), (4,5)}
    (maskToEdges_subset _) (by decide)
  simp only [Finset.prod_empty, one_mul] at h16
  rw [h16]
  have hlistC4 : canonC4 = {(0,1), (1,2), (2,3), (0,3)} := by decide
  have hterm5 : ∀ v5 : Fin 5 → Fin 16,
      let v := consZero16 v5
      (∏ e ∈ canonC4, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ ({(0,2), (1,3), (0,4), (1,4), (2,4), (3,4), (0,5), (1,5), (2,5), (3,5), (4,5)} : Finset (Fin 6 × Fin 6)),
        Wbase4 c (xor16 (v e.1) (v e.2))) =
      (1 / (113 : ℚ) ^ 15) *
      ((d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val * d4Int c 0 (v5 2).val *
        w4Int c (v5 1).val * w4Int c (x16 (v5 0).val (v5 2).val) *
        ((w4Int c (v5 3).val * w4Int c (x16 (v5 0).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 2).val (v5 3).val)) *
         (w4Int c (v5 4).val * w4Int c (x16 (v5 0).val (v5 4).val) * w4Int c (x16 (v5 1).val (v5 4).val) * w4Int c (x16 (v5 2).val (v5 4).val)) *
         w4Int c (x16 (v5 3).val (v5 4).val)) : Int) : ℚ) := by
    intro v5; dsimp only; rw [hlistC4]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton]
    have hc0 : consZero16 v5 0 = 0 := rfl; have hc1 : consZero16 v5 1 = v5 0 := rfl
    have hc2 : consZero16 v5 2 = v5 1 := rfl; have hc3 : consZero16 v5 3 = v5 2 := rfl
    have hc4 : consZero16 v5 4 = v5 3 := rfl; have hc5 : consZero16 v5 5 = v5 4 := rfl
    have h0x : ∀ x : Fin 16, xor16 0 x = x := by decide
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, h0x, ← d4Int_cast, wbase4_eq_int, ← x16_eq_xor16, Fin.val_zero]
    unfold w4Int; cases c <;> (simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring)
  simp_rw [hterm5, ← Finset.mul_sum]
  rw [← mul_assoc]
  have hc16 : (16 : ℚ) * (1 / (113 : ℚ) ^ 15) = 16 / (113 : ℚ) ^ 15 := by ring
  rw [hc16]; congr 1; norm_cast
  rw [sum_fin5_fin16 (fun v1 v2 v3 v4 v5 =>
      d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
      w4Int c v2.val * w4Int c (x16 v1.val v3.val) *
      ((w4Int c v4.val * w4Int c (x16 v1.val v4.val) * w4Int c (x16 v2.val v4.val) * w4Int c (x16 v3.val v4.val)) *
       (w4Int c v5.val * w4Int c (x16 v1.val v5.val) * w4Int c (x16 v2.val v5.val) * w4Int c (x16 v3.val v5.val)) *
       w4Int c (x16 v4.val v5.val)))]
  simp only [← Finset.mul_sum]
  have hw45 : ∀ v1 v2 v3 : Fin 16,
      (∑ v4 : Fin 16, ∑ v5 : Fin 16,
        (w4Int c v4.val * w4Int c (x16 v1.val v4.val) * w4Int c (x16 v2.val v4.val) * w4Int c (x16 v3.val v4.val)) *
        (w4Int c v5.val * w4Int c (x16 v1.val v5.val) * w4Int c (x16 v2.val v5.val) * w4Int c (x16 v3.val v5.val)) *
        w4Int c (x16 v4.val v5.val)) =
      walsh16
        (fun x => w4Int c x * w4Int c (x16 v1.val x) * w4Int c (x16 v2.val x) * w4Int c (x16 v3.val x))
        (fun x => w4Int c x * w4Int c (x16 v1.val x) * w4Int c (x16 v2.val x) * w4Int c (x16 v3.val x))
        (fwhtW4 c) := by
    intro v1 v2 v3
    symm
    exact walsh16_eq_sum _ _ (w4Int c) (fwhtW4 c) (fun k => by cases c; exact fwhtWB4_eq k; exact fwhtWR4_eq k)
  simp_rw [hw45]
  exact sum_c4_eq_c4Triples c (fun v1 v2 v3 =>
    let a : Nat → Int := fun x => w4Int c x * w4Int c (x16 v1 x) * w4Int c (x16 v2 x) * w4Int c (x16 v3 x)
    walsh16 a a (fwhtW4 c))

private lemma c4WInner_01 (c : Bool) :
    c4WInner c 0 1 = (16 * 16 / ((2 : ℚ) ^ 5 * (113 : ℚ) ^ 10)) * (evalC4_01 c : ℚ) := by
  unfold c4WInner; dsimp only
  have hnzCard : (E_nz (wC4 0 1)).card = 5 := by decide
  have heq : E_eq (wC4 0 1) \ canonC4 = {(0,2), (1,3), (0,4), (1,4), (2,4), (3,4)} := by decide
  have hcok : (E_nz (wC4 0 1)).powerset.filter (isCoker (wC4 0 1)) = {∅} := coker_wC4_01
  rw [hcok, hnzCard, heq]
  simp only [Finset.sum_singleton, Finset.prod_empty, one_mul]
  have h16 := sum_v_fix_v0 c ∅ canonC4 {(0,2), (1,3), (0,4), (1,4), (2,4), (3,4)}
    (maskToEdges_subset _) (by decide)
  simp only [Finset.prod_empty, one_mul] at h16
  rw [h16]
  have hlistC4 : canonC4 = {(0,1), (1,2), (2,3), (0,3)} := by decide
  have hterm5 : ∀ v5 : Fin 5 → Fin 16,
      let v := consZero16 v5
      (∏ e ∈ canonC4, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ ({(0,2), (1,3), (0,4), (1,4), (2,4), (3,4)} : Finset (Fin 6 × Fin 6)),
        Wbase4 c (xor16 (v e.1) (v e.2))) =
      (1 / (113 : ℚ) ^ 10) *
      ((d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val * d4Int c 0 (v5 2).val *
        w4Int c (v5 1).val * w4Int c (x16 (v5 0).val (v5 2).val) *
        (w4Int c (v5 3).val * w4Int c (x16 (v5 0).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 2).val (v5 3).val)) : Int) : ℚ) := by
    intro v5; dsimp only; rw [hlistC4]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton]
    have hc0 : consZero16 v5 0 = 0 := rfl; have hc1 : consZero16 v5 1 = v5 0 := rfl
    have hc2 : consZero16 v5 2 = v5 1 := rfl; have hc3 : consZero16 v5 3 = v5 2 := rfl
    have hc4 : consZero16 v5 4 = v5 3 := rfl
    have h0x : ∀ x : Fin 16, xor16 0 x = x := by decide
    simp only [hc0, hc1, hc2, hc3, hc4, h0x, ← d4Int_cast, wbase4_eq_int, ← x16_eq_xor16, Fin.val_zero]
    unfold w4Int; cases c <;> (simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring)
  simp_rw [hterm5, ← Finset.mul_sum]
  have hcoef : (1 / (2 : ℚ) ^ 5) * (16 * ((1 / (113 : ℚ) ^ 10) *
      ∑ v5 : Fin 5 → Fin 16,
        ((d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val * d4Int c 0 (v5 2).val *
          w4Int c (v5 1).val * w4Int c (x16 (v5 0).val (v5 2).val) *
          (w4Int c (v5 3).val * w4Int c (x16 (v5 0).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 2).val (v5 3).val)) : Int) : ℚ))) =
      (16 / ((2 : ℚ) ^ 5 * (113 : ℚ) ^ 10)) *
      ((∑ v5 : Fin 5 → Fin 16,
        d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val * d4Int c 0 (v5 2).val *
        w4Int c (v5 1).val * w4Int c (x16 (v5 0).val (v5 2).val) *
        (w4Int c (v5 3).val * w4Int c (x16 (v5 0).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 2).val (v5 3).val)) : Int) : ℚ) := by
    push_cast; ring
  rw [hcoef]
  have hint :
      (∑ v5 : Fin 5 → Fin 16,
        d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val * d4Int c 0 (v5 2).val *
        w4Int c (v5 1).val * w4Int c (x16 (v5 0).val (v5 2).val) *
        (w4Int c (v5 3).val * w4Int c (x16 (v5 0).val (v5 3).val) * w4Int c (x16 (v5 1).val (v5 3).val) * w4Int c (x16 (v5 2).val (v5 3).val))) =
      16 * evalC4_01 c := by
    rw [sum_fin5_fin16 (fun v1 v2 v3 v4 _ =>
        d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
        w4Int c v2.val * w4Int c (x16 v1.val v3.val) *
        (w4Int c v4.val * w4Int c (x16 v1.val v4.val) * w4Int c (x16 v2.val v4.val) * w4Int c (x16 v3.val v4.val)))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hmul : ∀ (v1 v2 v3 : Fin 16),
        (∑ v4 : Fin 16, (16 : Int) * (d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
          w4Int c v2.val * w4Int c (x16 v1.val v3.val) *
          (w4Int c v4.val * w4Int c (x16 v1.val v4.val) * w4Int c (x16 v2.val v4.val) * w4Int c (x16 v3.val v4.val)))) =
        16 * (d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
          w4Int c v2.val * w4Int c (x16 v1.val v3.val) *
          sum16 (fun x => w4Int c x * w4Int c (x16 v1.val x) * w4Int c (x16 v2.val x) * w4Int c (x16 v3.val x))) := by
      intro v1 v2 v3
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        ← sum16_eq_fin16 (fun x => w4Int c x * w4Int c (x16 v1.val x) * w4Int c (x16 v2.val x) * w4Int c (x16 v3.val x))]
    simp_rw [hmul, ← Finset.mul_sum]
    congr 1
    exact sum_c4_eq_c4Triples c (fun v1 v2 v3 =>
      sum16 (fun x => w4Int c x * w4Int c (x16 v1 x) * w4Int c (x16 v2 x) * w4Int c (x16 v3 x)))
  rw [hint]; push_cast; ring

private lemma c4WInner_11 (c : Bool) :
    c4WInner c 1 1 = (16 / ((2 : ℚ) ^ 8 * (113 : ℚ) ^ 7)) * (evalC4_11 c : ℚ) := by
  unfold c4WInner; dsimp only
  have hnzCard : (E_nz (wC4 1 1)).card = 8 := by decide
  have heq : E_eq (wC4 1 1) \ canonC4 = {(0,2), (1,3), (4,5)} := by decide
  have hcok : (E_nz (wC4 1 1)).powerset.filter (isCoker (wC4 1 1)) =
      (coker11Masks.map maskToEdges).toFinset := coker_wC4_11
  have hnodup : (coker11Masks.map maskToEdges).Nodup := by decide
  rw [hcok, hnzCard, heq]
  have hsumList :
      (∑ S ∈ (coker11Masks.map maskToEdges).toFinset,
        ∑ v : Fin 6 → Fin 16,
          (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
          (∏ e ∈ canonC4, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ ({(0,2), (1,3), (4,5)} : Finset (Fin 6 × Fin 6)), Wbase4 c (xor16 (v e.1) (v e.2)))) =
      (coker11Masks.map fun sM =>
        ∑ v : Fin 6 → Fin 16,
          (∏ e ∈ maskToEdges sM, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
          (∏ e ∈ canonC4, D4 c (v e.1) (v e.2)) *
          (∏ e ∈ ({(0,2), (1,3), (4,5)} : Finset (Fin 6 × Fin 6)), Wbase4 c (xor16 (v e.1) (v e.2)))).sum := by
    rw [List.sum_toFinset _ hnodup, List.map_map]; rfl
  rw [hsumList]
  -- Evaluate each of the 8 cokernel masks via sum_v_fix_v0 + walsh16_eq_sum + sum_c4_eq_c4Triples!
  have htermS : ∀ (idxL : List Nat) (sM : Nat),
      (maskToEdges sM).card % 2 = 0 →
      (maskToEdges sM = (idxL.flatMap fun i => [((⟨i % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6), (4 : Fin 6)),
                                                ((⟨i % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6), (5 : Fin 6))]).toFinset) →
      (idxL.Nodup ∧ ∀ i ∈ idxL, i < 4) →
      (∑ v : Fin 6 → Fin 16,
        (∏ e ∈ maskToEdges sM, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
        (∏ e ∈ canonC4, D4 c (v e.1) (v e.2)) *
        (∏ e ∈ ({(0,2), (1,3), (4,5)} : Finset (Fin 6 × Fin 6)), Wbase4 c (xor16 (v e.1) (v e.2)))) =
      ((16 : ℚ) / (113 : ℚ) ^ 7) *
      ((∑ v1 : Fin 16, ∑ v2 : Fin 16, ∑ v3 : Fin 16,
        d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
        w4Int c v2.val * w4Int c (x16 v1.val v3.val) *
        c4_11_term c v1.val v2.val v3.val idxL : Int) : ℚ) := by
    intro idxL sM heven hSm hNodup
    have h16 := sum_v_fix_v0 c (maskToEdges sM) canonC4 {(0,2), (1,3), (4,5)}
      (maskToEdges_subset _) (by decide)
    rw [h16]
    have hlistC4 : canonC4 = {(0,1), (1,2), (2,3), (0,3)} := by decide
    have hSsign : ∀ v : Fin 6 → Fin 16,
        (∏ e ∈ maskToEdges sM, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) =
        ((∏ e ∈ maskToEdges sM, sgnQInt (xor16 (v e.1) (v e.2)).val : Int) : ℚ) := by
      intro v
      have hp : ∀ e ∈ maskToEdges sM,
          sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2)))) =
          (if c then (-1 : ℚ) else 1) * (sgnQInt (xor16 (v e.1) (v e.2)).val : ℚ) := fun e _ => by
        rw [← sgnQColorInt_cast]; unfold sgnQColorInt; cases c <;> simp
      rw [Finset.prod_congr rfl hp, Finset.prod_mul_distrib, Finset.prod_const]
      push_cast
      have hpow : (if c then (-1 : ℚ) else 1) ^ (maskToEdges sM).card = 1 := by
        cases c
        · simp
        · simp [Even.neg_one_pow (Nat.even_iff.mpr heven)]
      rw [hpow, one_mul]
    have hprodIdx : ∀ v5 : Fin 5 → Fin 16,
        let v := consZero16 v5
        let vs : Nat → Nat := fun i => match i with | 0 => 0 | 1 => (v5 0).val | 2 => (v5 1).val | _ => (v5 2).val
        (∏ e ∈ maskToEdges sM, sgnQInt (xor16 (v e.1) (v e.2)).val) =
        (idxL.foldl (fun p i => p * sgnQInt (x16 (vs i) (v5 3).val)) 1) *
        (idxL.foldl (fun p i => p * sgnQInt (x16 (vs i) (v5 4).val)) 1) := by
      intro v5; dsimp only
      rw [hSm]
      set v := consZero16 v5
      set vs : Nat → Nat := fun i => match i with | 0 => 0 | 1 => (v5 0).val | 2 => (v5 1).val | _ => (v5 2).val
      have hflatNodup : (idxL.flatMap fun i => [((⟨i % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6), (4 : Fin 6)),
                                                ((⟨i % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6), (5 : Fin 6))]).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun i _ => by simp, ?_⟩
        refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hNodup.1
        have ha4 := hNodup.2 a ha; have hb4 := hNodup.2 b hb
        intro e he1 he2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
          (have hf := congrArg (fun p : Fin 6 × Fin 6 => p.1.val) h; simp at hf; omega)
      rw [List.prod_toFinset _ hflatNodup]
      have hfold_mul : ∀ (l : List Nat) (acc : Int) (f : Nat → Int),
          l.foldl (fun p i => p * f i) acc = acc * l.foldl (fun p i => p * f i) 1 := by
        intro l; induction l with
        | nil => intro acc _; simp
        | cons hd tl ih =>
          intro acc f; simp only [List.foldl_cons, one_mul]
          rw [ih (acc * f hd), ih (f hd)]; ring
      have hgen : ∀ l : List Nat, (∀ i ∈ l, i < 4) →
          ((l.flatMap fun i => [((⟨i % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6), (4 : Fin 6)),
                                ((⟨i % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6), (5 : Fin 6))]).map
            fun e => sgnQInt (xor16 (v e.1) (v e.2)).val).prod =
          (l.foldl (fun p i => p * sgnQInt (x16 (vs i) (v5 3).val)) 1) *
          (l.foldl (fun p i => p * sgnQInt (x16 (vs i) (v5 4).val)) 1) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hlt
          have hhd := hlt hd (List.mem_cons_self ..)
          simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
            List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.foldl_cons, one_mul]
          rw [ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
          rw [hfold_mul tl (sgnQInt (x16 (vs hd) (v5 3).val)),
              hfold_mul tl (sgnQInt (x16 (vs hd) (v5 4).val))]
          have hvs : (v ⟨hd % 6, Nat.mod_lt _ (by decide)⟩).val = vs hd := by
            match hd, hhd with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | _ + 4, h => omega
          have hv4 : v 4 = v5 3 := rfl
          have hv5 : v 5 = v5 4 := rfl
          rw [hv4, hv5, ← x16_eq_xor16, ← x16_eq_xor16, hvs]
          ring
      exact hgen idxL hNodup.2
    have hterm5 : ∀ v5 : Fin 5 → Fin 16,
        let v := consZero16 v5
        let vs : Nat → Nat := fun i => match i with | 0 => 0 | 1 => (v5 0).val | 2 => (v5 1).val | _ => (v5 2).val
        (∏ e ∈ maskToEdges sM, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
        (∏ e ∈ canonC4, D4 c (v e.1) (v e.2)) *
        (∏ e ∈ ({(0,2), (1,3), (4,5)} : Finset (Fin 6 × Fin 6)), Wbase4 c (xor16 (v e.1) (v e.2))) =
        (1 / (113 : ℚ) ^ 7) *
        ((d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val * d4Int c 0 (v5 2).val *
          w4Int c (v5 1).val * w4Int c (x16 (v5 0).val (v5 2).val) *
          ((idxL.foldl (fun p i => p * sgnQInt (x16 (vs i) (v5 3).val)) 1) *
           (idxL.foldl (fun p i => p * sgnQInt (x16 (vs i) (v5 4).val)) 1) *
           w4Int c (x16 (v5 3).val (v5 4).val)) : Int) : ℚ) := by
      intro v5; dsimp only
      rw [hSsign, hprodIdx v5, hlistC4]
      repeat rw [Finset.prod_insert (by decide)]
      simp only [Finset.prod_singleton]
      have hc0 : consZero16 v5 0 = 0 := rfl; have hc1 : consZero16 v5 1 = v5 0 := rfl
      have hc2 : consZero16 v5 2 = v5 1 := rfl; have hc3 : consZero16 v5 3 = v5 2 := rfl
      have hc4 : consZero16 v5 4 = v5 3 := rfl; have hc5 : consZero16 v5 5 = v5 4 := rfl
      have h0x : ∀ x : Fin 16, xor16 0 x = x := by decide
      simp only [hc0, hc1, hc2, hc3, hc4, hc5, h0x, ← d4Int_cast, wbase4_eq_int, ← x16_eq_xor16, Fin.val_zero]
      unfold w4Int; cases c <;> (simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring)
    simp_rw [hterm5, ← Finset.mul_sum]
    rw [← mul_assoc]
    have hc16 : (16 : ℚ) * (1 / (113 : ℚ) ^ 7) = (16 : ℚ) / (113 : ℚ) ^ 7 := by ring
    rw [hc16]; congr 1; norm_cast
    rw [sum_fin5_fin16 (fun v1 v2 v3 v4 v5 =>
        let vs : Nat → Nat := fun i => match i with | 0 => 0 | 1 => v1.val | 2 => v2.val | _ => v3.val
        d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
        w4Int c v2.val * w4Int c (x16 v1.val v3.val) *
        ((idxL.foldl (fun p i => p * sgnQInt (x16 (vs i) v4.val)) 1) *
         (idxL.foldl (fun p i => p * sgnQInt (x16 (vs i) v5.val)) 1) *
         w4Int c (x16 v4.val v5.val)))]
    simp only [← Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v1 _
    apply Finset.sum_congr rfl; intro v2 _
    apply Finset.sum_congr rfl; intro v3 _
    congr 1
    unfold c4_11_term; dsimp only
    symm
    exact walsh16_eq_sum _ _ (w4Int c) (fwhtW4 c) (fun k => by cases c; exact fwhtWB4_eq k; exact fwhtWR4_eq k)
  -- Apply htermS to each of the 8 masks in coker11Masks!
  unfold coker11Masks
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [htermS [] _ (by decide) (by decide) (by decide),
      htermS [0, 1] _ (by decide) (by decide) (by decide),
      htermS [0, 2] _ (by decide) (by decide) (by decide),
      htermS [0, 3] _ (by decide) (by decide) (by decide),
      htermS [1, 2] _ (by decide) (by decide) (by decide),
      htermS [1, 3] _ (by decide) (by decide) (by decide),
      htermS [2, 3] _ (by decide) (by decide) (by decide),
      htermS [0, 1, 2, 3] _ (by decide) (by decide) (by decide)]
  -- Pull out (16 / 113^7) and combine the 8 sums inside ∑ v1 v2 v3!
  have hcombine :
      ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Int,
        (1 / (2 : ℚ) ^ 8) *
        (((16 : ℚ) / (113 : ℚ) ^ 7) * (a0 : ℚ) + (((16 : ℚ) / (113 : ℚ) ^ 7) * (a1 : ℚ) +
        (((16 : ℚ) / (113 : ℚ) ^ 7) * (a2 : ℚ) + (((16 : ℚ) / (113 : ℚ) ^ 7) * (a3 : ℚ) +
        (((16 : ℚ) / (113 : ℚ) ^ 7) * (a4 : ℚ) + (((16 : ℚ) / (113 : ℚ) ^ 7) * (a5 : ℚ) +
        (((16 : ℚ) / (113 : ℚ) ^ 7) * (a6 : ℚ) + ((16 : ℚ) / (113 : ℚ) ^ 7) * (a7 : ℚ)))))))) =
        ((16 : ℚ) / ((2 : ℚ) ^ 8 * (113 : ℚ) ^ 7)) * ((a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 : Int) : ℚ) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7; push_cast; ring
  rw [hcombine]
  congr 1
  apply congrArg (Int.cast : Int → ℚ)
  have hsum8 : ∀ (B f0 f1 f2 f3 f4 f5 f6 f7 : Fin 16 → Fin 16 → Fin 16 → Int),
      (∑ v1, ∑ v2, ∑ v3, B v1 v2 v3 * f0 v1 v2 v3) +
      (∑ v1, ∑ v2, ∑ v3, B v1 v2 v3 * f1 v1 v2 v3) +
      (∑ v1, ∑ v2, ∑ v3, B v1 v2 v3 * f2 v1 v2 v3) +
      (∑ v1, ∑ v2, ∑ v3, B v1 v2 v3 * f3 v1 v2 v3) +
      (∑ v1, ∑ v2, ∑ v3, B v1 v2 v3 * f4 v1 v2 v3) +
      (∑ v1, ∑ v2, ∑ v3, B v1 v2 v3 * f5 v1 v2 v3) +
      (∑ v1, ∑ v2, ∑ v3, B v1 v2 v3 * f6 v1 v2 v3) +
      (∑ v1, ∑ v2, ∑ v3, B v1 v2 v3 * f7 v1 v2 v3) =
      ∑ v1, ∑ v2, ∑ v3, B v1 v2 v3 *
        (f0 v1 v2 v3 + f1 v1 v2 v3 + f2 v1 v2 v3 + f3 v1 v2 v3 +
         f4 v1 v2 v3 + f5 v1 v2 v3 + f6 v1 v2 v3 + f7 v1 v2 v3) := by
    intro B f0 f1 f2 f3 f4 f5 f6 f7
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v1 _
    apply Finset.sum_congr rfl; intro v2 _
    apply Finset.sum_congr rfl; intro v3 _
    ring
  rw [hsum8
    (fun v1 v2 v3 => d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
      w4Int c v2.val * w4Int c (x16 v1.val v3.val))
    (fun v1 v2 v3 => c4_11_term c v1.val v2.val v3.val [])
    (fun v1 v2 v3 => c4_11_term c v1.val v2.val v3.val [0, 1])
    (fun v1 v2 v3 => c4_11_term c v1.val v2.val v3.val [0, 2])
    (fun v1 v2 v3 => c4_11_term c v1.val v2.val v3.val [0, 3])
    (fun v1 v2 v3 => c4_11_term c v1.val v2.val v3.val [1, 2])
    (fun v1 v2 v3 => c4_11_term c v1.val v2.val v3.val [1, 3])
    (fun v1 v2 v3 => c4_11_term c v1.val v2.val v3.val [2, 3])
    (fun v1 v2 v3 => c4_11_term c v1.val v2.val v3.val [0, 1, 2, 3])]
  have hfold8 : ∀ (v1 v2 v3 : Nat),
      c4_11_term c v1 v2 v3 [] + c4_11_term c v1 v2 v3 [0, 1] +
      c4_11_term c v1 v2 v3 [0, 2] + c4_11_term c v1 v2 v3 [0, 3] +
      c4_11_term c v1 v2 v3 [1, 2] + c4_11_term c v1 v2 v3 [1, 3] +
      c4_11_term c v1 v2 v3 [2, 3] + c4_11_term c v1 v2 v3 [0, 1, 2, 3] =
      coker11Pairs.foldl (fun a2 idxL => a2 + c4_11_term c v1 v2 v3 idxL) 0 := by
    intro v1 v2 v3; unfold coker11Pairs; simp only [List.foldl_cons, List.foldl_nil, zero_add]
  refine (Finset.sum_congr rfl fun v1 _ =>
    Finset.sum_congr rfl fun v2 _ =>
      Finset.sum_congr rfl fun v3 _ => congrArg _ (hfold8 v1.val v2.val v3.val)).trans ?_
  unfold evalC4_11; dsimp only
  exact sum_c4_eq_c4Triples c (fun v1 v2 v3 =>
    coker11Pairs.foldl (fun a2 idxL => a2 + c4_11_term c v1 v2 v3 idxL) 0)

private lemma c4WInner_12 (c : Bool) :
    c4WInner c 1 2 = (16 * 256 / ((2 : ℚ) ^ 9 * (113 : ℚ) ^ 6)) * (evalC4_12 c : ℚ) := by
  unfold c4WInner; dsimp only
  have hnzCard : (E_nz (wC4 1 2)).card = 9 := by decide
  have heq : E_eq (wC4 1 2) \ canonC4 = {(0,2), (1,3)} := by decide
  have hcok : (E_nz (wC4 1 2)).powerset.filter (isCoker (wC4 1 2)) = {∅} := coker_wC4_12
  rw [hcok, hnzCard, heq]
  simp only [Finset.sum_singleton, Finset.prod_empty, one_mul]
  have h16 := sum_v_fix_v0 c ∅ canonC4 {(0,2), (1,3)} (maskToEdges_subset _) (by decide)
  simp only [Finset.prod_empty, one_mul] at h16
  rw [h16]
  have hlistC4 : canonC4 = {(0,1), (1,2), (2,3), (0,3)} := by decide
  have hterm5 : ∀ v5 : Fin 5 → Fin 16,
      let v := consZero16 v5
      (∏ e ∈ canonC4, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ ({(0,2), (1,3)} : Finset (Fin 6 × Fin 6)), Wbase4 c (xor16 (v e.1) (v e.2))) =
      (1 / (113 : ℚ) ^ 6) *
      ((d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val * d4Int c 0 (v5 2).val *
        w4Int c (v5 1).val * w4Int c (x16 (v5 0).val (v5 2).val) : Int) : ℚ) := by
    intro v5; dsimp only; rw [hlistC4]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton]
    have hc0 : consZero16 v5 0 = 0 := rfl; have hc1 : consZero16 v5 1 = v5 0 := rfl
    have hc2 : consZero16 v5 2 = v5 1 := rfl; have hc3 : consZero16 v5 3 = v5 2 := rfl
    have h0x : ∀ x : Fin 16, xor16 0 x = x := by decide
    simp only [hc0, hc1, hc2, hc3, h0x, ← d4Int_cast, wbase4_eq_int, ← x16_eq_xor16, Fin.val_zero]
    unfold w4Int; cases c <;> (simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring)
  simp_rw [hterm5, ← Finset.mul_sum]
  have hcoef : (1 / (2 : ℚ) ^ 9) * (16 * ((1 / (113 : ℚ) ^ 6) *
      ∑ v5 : Fin 5 → Fin 16,
        ((d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val * d4Int c 0 (v5 2).val *
          w4Int c (v5 1).val * w4Int c (x16 (v5 0).val (v5 2).val) : Int) : ℚ))) =
      (16 / ((2 : ℚ) ^ 9 * (113 : ℚ) ^ 6)) *
      ((∑ v5 : Fin 5 → Fin 16,
        d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val * d4Int c 0 (v5 2).val *
        w4Int c (v5 1).val * w4Int c (x16 (v5 0).val (v5 2).val) : Int) : ℚ) := by
    push_cast; ring
  rw [hcoef]
  have hint :
      (∑ v5 : Fin 5 → Fin 16,
        d4Int c 0 (v5 0).val * d4Int c (v5 0).val (v5 1).val * d4Int c (v5 1).val (v5 2).val * d4Int c 0 (v5 2).val *
        w4Int c (v5 1).val * w4Int c (x16 (v5 0).val (v5 2).val)) =
      256 * evalC4_12 c := by
    rw [sum_fin5_fin16 (fun v1 v2 v3 _ _ =>
        d4Int c 0 v1.val * d4Int c v1.val v2.val * d4Int c v2.val v3.val * d4Int c 0 v3.val *
        w4Int c v2.val * w4Int c (x16 v1.val v3.val))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h256 : ∀ x : Int, (16 : Int) * (16 * x) = 256 * x := fun x => by ring
    simp_rw [h256, ← Finset.mul_sum]
    congr 1
    have h1 := sum_c4_eq_c4Triples c (fun _ _ _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    unfold evalC4_12
    have hns : ∀ (l : List (Nat × Nat × Nat)) (acc : Int),
        l.foldl (fun a (v1, v2, v3) =>
          let base := d4Int c 0 v1 * d4Int c v1 v2 * d4Int c v2 v3 * d4Int c 0 v3 * w4Int c v2 * w4Int c (x16 v1 v3)
          if base == 0 then a else a + base) acc =
        l.foldl (fun a (v1, v2, v3) =>
          a + d4Int c 0 v1 * d4Int c v1 v2 * d4Int c v2 v3 * d4Int c 0 v3 * w4Int c v2 * w4Int c (x16 v1 v3)) acc := by
      intro l; induction l with
      | nil => intro acc; rfl
      | cons hd tl ih =>
        rcases hd with ⟨v1, v2, v3⟩; intro acc
        simp only [List.foldl_cons]
        set base := d4Int c 0 v1 * d4Int c v1 v2 * d4Int c v2 v3 * d4Int c 0 v3 * w4Int c v2 * w4Int c (x16 v1 v3)
        by_cases h0 : (base == 0) = true
        · rw [ite_eq_left h0, beq_iff_eq.mp h0, add_zero]; exact ih acc
        · rw [ite_eq_right h0]; exact ih (acc + base)
    exact hns c4Triples 0
  rw [hint]; push_cast; ring

-- ============================================================================
-- 5. Exact Delta Color Density Total (`A_4 δ^4 + A_6 δ^6 + A_8 δ^8`)
-- ============================================================================

theorem deltaColorDensity_sum :
    deltaColorDensity true + deltaColorDensity false =
      (-4163658136822087680 : ℚ) / 6451130939727446197512699904 := by
  rw [deltaColorDensity_eq_3orbits true, deltaColorDensity_eq_3orbits false]
  rw [deltaTerm_canonC4_eq_4orbits true, deltaTerm_canonC4_eq_4orbits false]
  rw [c4WInner_00 true, c4WInner_01 true, c4WInner_11 true, c4WInner_12 true]
  rw [c4WInner_00 false, c4WInner_01 false, c4WInner_11 false, c4WInner_12 false]
  rw [deltaTerm_canonC6 true, deltaTerm_canonC6 false]
  rw [deltaTerm_canonK24 true, deltaTerm_canonK24 false]
  rw [evalC4_00_true, evalC4_00_false, evalC4_01_true, evalC4_01_false,
      evalC4_11_true, evalC4_11_false, evalC4_12_true, evalC4_12_false,
      evalC6Int_true, evalC6Int_false, evalK24Int_true, evalK24Int_false]
  norm_num

end QuenchCerts
