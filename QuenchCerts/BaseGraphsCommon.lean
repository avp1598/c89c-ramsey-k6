module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import QuenchCerts.GraphonDef
public import QuenchCerts.Witness89c
public import QuenchCerts.Algebra89c
public import QuenchCerts.Kernel16

/-
  QuenchCerts/BaseGraphsCommon.lean — Exact algebraic bridge from the 6-vertex `Fin 16`
  base graph sum to the kernel-reducible Walsh + `Aut_linear(Q4, F4)` evaluator `eval2gWalsh`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section


namespace QuenchCerts

open Finset BigOperators

-- ============================================================================
-- 1. Canonical 15-edge enumeration and bitmask conversion on K_6
-- ============================================================================

/-- The `k`-th edge `(i, j)` (`i < j`) of `K_6` for `k : Fin 15`. -/
def edgeAt (k : Fin 15) : Fin 6 × Fin 6 :=
  match k.val with
  | 0 => (0, 1)  | 1 => (0, 2)  | 2 => (0, 3)  | 3 => (0, 4)  | 4 => (0, 5)
  | 5 => (1, 2)  | 6 => (1, 3)  | 7 => (1, 4)  | 8 => (1, 5)
  | 9 => (2, 3)  | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5) | _ => (4, 5)

/-- Index `0..14` of an ordered pair `(i, j)` (`i < j`) in `edgeFinset 6` (else `15`). -/
def edgeIdx (e : Fin 6 × Fin 6) : Nat :=
  match e.1.val, e.2.val with
  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => 2  | 0, 4 => 3  | 0, 5 => 4
  | 1, 2 => 5  | 1, 3 => 6  | 1, 4 => 7  | 1, 5 => 8
  | 2, 3 => 9  | 2, 4 => 10 | 2, 5 => 11
  | 3, 4 => 12 | 3, 5 => 13 | 4, 5 => 14
  | _, _ => 15

/-- Edge finset decoded from a 15-bit mask. -/
def maskToEdges (m : Nat) : Finset (Fin 6 × Fin 6) :=
  (edgeFinset 6).filter fun e => ((m >>> edgeIdx e) &&& 1) == 1

lemma maskToEdges_subset (m : Nat) : maskToEdges m ⊆ edgeFinset 6 :=
  Finset.filter_subset _ _

lemma edgeAt_mem (k : Fin 15) : edgeAt k ∈ edgeFinset 6 := by
  decide +revert

lemma edgeIdx_edgeAt (k : Fin 15) : edgeIdx (edgeAt k) = k.val := by
  decide +revert

lemma edgeIdx_lt15 {e : Fin 6 × Fin 6} (he : e ∈ edgeFinset 6) : edgeIdx e < 15 := by
  revert he; revert e; decide

lemma edgeAt_edgeIdx {e : Fin 6 × Fin 6} (he : e ∈ edgeFinset 6) :
    edgeAt ⟨edgeIdx e, edgeIdx_lt15 he⟩ = e := by
  revert he; revert e; decide

/-- Explicit equivalence `Fin 15 ≃ {e // e ∈ edgeFinset 6}`. -/
def edgeFin15Equiv : Fin 15 ≃ {e : Fin 6 × Fin 6 // e ∈ edgeFinset 6} where
  toFun k := ⟨edgeAt k, edgeAt_mem k⟩
  invFun e := ⟨edgeIdx e.1, edgeIdx_lt15 e.2⟩
  left_inv k := by ext; exact edgeIdx_edgeAt k
  right_inv e := by ext1; exact edgeAt_edgeIdx e.2

lemma prod_edgeFinset6 {α : Type*} [CommMonoid α] (g : Fin 6 × Fin 6 → α) :
    (∏ e ∈ edgeFinset 6, g e) = ∏ k : Fin 15, g (edgeAt k) := by
  rw [← Finset.prod_attach (edgeFinset 6)]
  exact (Fintype.prod_equiv edgeFin15Equiv (fun k => g (edgeAt k)) (fun e => g e.1) (fun _ => rfl)).symm

lemma prod_maskToEdges {α : Type*} [CommMonoid α] (m : Nat) (g : Fin 6 × Fin 6 → α) :
    (∏ e ∈ maskToEdges m, g e) =
      ∏ k : Fin 15, if ((m >>> k.val) &&& 1) == 1 then g (edgeAt k) else 1 := by
  unfold maskToEdges
  rw [Finset.prod_filter, prod_edgeFinset6]
  apply Finset.prod_congr rfl
  intro k _
  rw [edgeIdx_edgeAt]

lemma card_maskToEdges (m : Nat) :
    (maskToEdges m).card = ∑ k : Fin 15, if ((m >>> k.val) &&& 1) == 1 then 1 else 0 := by
  unfold maskToEdges
  rw [Finset.card_filter, ← Finset.sum_coe_sort (edgeFinset 6)]
  have h := (Fintype.sum_equiv edgeFin15Equiv
    (fun k => if ((m >>> edgeIdx (edgeAt k)) &&& 1) == 1 then (1 : Nat) else 0)
    (fun e => if ((m >>> edgeIdx e.1) &&& 1) == 1 then (1 : Nat) else 0)
    (fun _ => rfl)).symm
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  rw [edgeIdx_edgeAt]

lemma bit_eq_testBit (x k : Nat) : (((x >>> k) &&& 1) == 1) = x.testBit k := by
  rw [Nat.testBit, Nat.and_comm 1]
  have hlt : ((x >>> k) &&& 1) < 2 := by
    rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  have h01 : ((x >>> k) &&& 1) = 0 ∨ ((x >>> k) &&& 1) = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

-- ============================================================================
-- 2. Kernel-reducible `mkFn`, `mkFwht45`, `orbs2`, and `eval2gWalsh`
-- ============================================================================

def mkFn (isRed : Bool) (eqM sM idx : Nat) : Nat → Int :=
  if ((eqM >>> idx) &&& 1) == 1 then (if isRed then wr4 else wb4)
  else if ((sM >>> idx) &&& 1) == 1 then sgnQInt
  else fun _ => 1

def mkFwht45 (isRed : Bool) (eqM _sM : Nat) : Nat → Int :=
  if ((eqM >>> 14) &&& 1) == 1 then (if isRed then fwhtWR4 else fwhtWB4)
  else fwhtSgnQ

def orbs2 : List (Nat × Nat × Int) := [(0, 0, 1), (0, 1, 4), (0, 2, 6), (0, 4, 4), (0, 10, 1), (1, 0, 4), (1, 1, 4), (1, 2, 12), (1, 3, 12), (1, 4, 12), (1, 5, 12), (1, 10, 4), (1, 11, 4), (2, 0, 6), (2, 1, 12), (2, 2, 6), (2, 4, 12), (2, 5, 24), (2, 6, 12), (2, 8, 6), (2, 9, 12), (2, 10, 6), (4, 0, 4), (4, 1, 12), (4, 2, 12), (4, 4, 4), (4, 8, 12), (4, 9, 12), (4, 10, 4), (4, 14, 4), (10, 0, 1), (10, 1, 4), (10, 2, 6), (10, 4, 4), (10, 10, 1)]

/-- Inner per-`(v1, v2)` Walsh body used by `eval2gWalsh`. -/
@[inline] def eval2gInner (isRed : Bool) (eqM sM : Nat) (v1 v2 : Nat) : Int :=
  let has45 := (((eqM ||| sM) >>> 14) &&& 1) == 1
  let e01 := mkFn isRed eqM sM 0;  let e02 := mkFn isRed eqM sM 1;  let e03 := mkFn isRed eqM sM 2
  let e04 := mkFn isRed eqM sM 3;  let e05 := mkFn isRed eqM sM 4;  let e12 := mkFn isRed eqM sM 5
  let e13 := mkFn isRed eqM sM 6;  let e14 := mkFn isRed eqM sM 7;  let e15 := mkFn isRed eqM sM 8
  let e23 := mkFn isRed eqM sM 9;  let e24 := mkFn isRed eqM sM 10; let e25 := mkFn isRed eqM sM 11
  let e34 := mkFn isRed eqM sM 12; let e35 := mkFn isRed eqM sM 13
  let fe45 := mkFwht45 isRed eqM sM
  let w12 := e01 v1 * e02 v2 * e12 (x16 v1 v2)
  if w12 == 0 then 0 else
  sum16 (fun v3 =>
    let w3 := w12 * e03 v3 * e13 (x16 v1 v3) * e23 (x16 v2 v3)
    if w3 == 0 then 0 else
    if !has45 then
      let s4 := sum16 (fun v4 => e04 v4 * e14 (x16 v1 v4) * e24 (x16 v2 v4) * e34 (x16 v3 v4))
      if s4 == 0 then 0 else
      let s5 := sum16 (fun v5 => e05 v5 * e15 (x16 v1 v5) * e25 (x16 v2 v5) * e35 (x16 v3 v5))
      w3 * s4 * s5
    else
      w3 * walsh16
        (fun v4 => e04 v4 * e14 (x16 v1 v4) * e24 (x16 v2 v4) * e34 (x16 v3 v4))
        (fun v5 => e05 v5 * e15 (x16 v1 v5) * e25 (x16 v2 v5) * e35 (x16 v3 v5))
        fe45)

/-- Exact kernel-reducible Walsh + `Aut_linear(Q4, F4)` evaluator for any 2-colored graph `(eqM, sM)`. -/
def eval2gWalsh (isRed : Bool) (eqM sM : Nat) : Int :=
  orbs2.foldl (fun acc (v1, v2, mult) =>
    let s3 := eval2gInner isRed eqM sM v1 v2
    if s3 == 0 then acc else acc + mult * s3) 0

-- ============================================================================
-- 3. Explicit Aut_linear(Q4, F4) (24 elements) and 35 pair orbits on Fin 16^2
-- ============================================================================

def aut4Basis (g : Fin 24) : Nat × Nat × Nat × Nat :=
  match g.val with
  | 0 => (1, 2, 4, 8)
  | 1 => (1, 2, 12, 8)
  | 2 => (1, 7, 4, 13)
  | 3 => (1, 7, 9, 13)
  | 4 => (1, 15, 9, 5)
  | 5 => (1, 15, 12, 5)
  | 6 => (3, 2, 4, 8)
  | 7 => (3, 2, 12, 8)
  | 8 => (3, 5, 4, 15)
  | 9 => (3, 5, 11, 15)
  | 10 => (3, 13, 11, 7)
  | 11 => (3, 13, 12, 7)
  | 12 => (6, 5, 4, 15)
  | 13 => (6, 5, 11, 15)
  | 14 => (6, 7, 4, 13)
  | 15 => (6, 7, 9, 13)
  | 16 => (6, 8, 9, 2)
  | 17 => (6, 8, 11, 2)
  | 18 => (14, 8, 9, 2)
  | 19 => (14, 8, 11, 2)
  | 20 => (14, 13, 11, 7)
  | 21 => (14, 13, 12, 7)
  | 22 => (14, 15, 9, 5)
  | 23 => (14, 15, 12, 5)
  | _ => (1, 2, 4, 8)

/-- Explicit `g`-th element of `Aut_linear(Q4, F4)` acting on `Fin 16`. -/
def aut4 (g : Fin 24) (x : Fin 16) : Fin 16 :=
  let (e0, e1, e2, e3) := aut4Basis g
  let y := (if (x.val &&& 1) != 0 then e0 else 0)
       ^^^ (if (x.val &&& 2) != 0 then e1 else 0)
       ^^^ (if (x.val &&& 4) != 0 then e2 else 0)
       ^^^ (if (x.val &&& 8) != 0 then e3 else 0)
  ⟨y % 16, Nat.mod_lt _ (by decide)⟩

/-- Inverse index of `g` in `Aut_linear(Q4, F4)`. -/
def aut4Inv (g : Fin 24) : Fin 24 :=
  match g.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨3, by decide⟩
  | 6 => ⟨6, by decide⟩
  | 7 => ⟨7, by decide⟩
  | 8 => ⟨14, by decide⟩
  | 9 => ⟨23, by decide⟩
  | 10 => ⟨22, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨12, by decide⟩
  | 13 => ⟨21, by decide⟩
  | 14 => ⟨8, by decide⟩
  | 15 => ⟨11, by decide⟩
  | 16 => ⟨16, by decide⟩
  | 17 => ⟨18, by decide⟩
  | 18 => ⟨17, by decide⟩
  | 19 => ⟨19, by decide⟩
  | 20 => ⟨20, by decide⟩
  | 21 => ⟨13, by decide⟩
  | 22 => ⟨10, by decide⟩
  | 23 => ⟨9, by decide⟩
  | _ => 0

lemma aut4_linear (g : Fin 24) (x y : Fin 16) :
    aut4 g (xor16 x y) = xor16 (aut4 g x) (aut4 g y) := by
  decide +revert

lemma aut4_left_inv (g : Fin 24) (x : Fin 16) : aut4 (aut4Inv g) (aut4 g x) = x := by
  decide +revert

lemma aut4_right_inv (g : Fin 24) (x : Fin 16) : aut4 g (aut4 (aut4Inv g) x) = x := by
  decide +revert

/-- `aut4 g` as an equivalence `Fin 16 ≃ Fin 16`. -/
def aut4Equiv (g : Fin 24) : Fin 16 ≃ Fin 16 where
  toFun := aut4 g
  invFun := aut4 (aut4Inv g)
  left_inv := aut4_left_inv g
  right_inv := aut4_right_inv g

lemma aut4_preserves_wr4 (g : Fin 24) (x : Fin 16) : wr4 (aut4 g x).val = wr4 x.val := by
  decide +revert

lemma aut4_preserves_wb4 (g : Fin 24) (x : Fin 16) : wb4 (aut4 g x).val = wb4 x.val := by
  decide +revert

lemma aut4_preserves_sgnQInt (g : Fin 24) (x : Fin 16) : sgnQInt (aut4 g x).val = sgnQInt x.val := by
  decide +revert

lemma aut4_preserves_mkFn (isRed : Bool) (eqM sM idx : Nat) (g : Fin 24) (x : Fin 16) :
    mkFn isRed eqM sM idx (aut4 g x).val = mkFn isRed eqM sM idx x.val := by
  unfold mkFn
  split_ifs
  · exact aut4_preserves_wr4 g x
  · exact aut4_preserves_wb4 g x
  · exact aut4_preserves_sgnQInt g x
  · rfl

/-- The 35 `(v1, v2)` orbit representatives and sizes as an indexed table `Fin 35`. -/
def orbs2Arr (i : Fin 35) : Fin 16 × Fin 16 × Int :=
  match i.val with
  | 0 => (⟨0, by decide⟩, ⟨0, by decide⟩, 1)
  | 1 => (⟨0, by decide⟩, ⟨1, by decide⟩, 4)
  | 2 => (⟨0, by decide⟩, ⟨2, by decide⟩, 6)
  | 3 => (⟨0, by decide⟩, ⟨4, by decide⟩, 4)
  | 4 => (⟨0, by decide⟩, ⟨10, by decide⟩, 1)
  | 5 => (⟨1, by decide⟩, ⟨0, by decide⟩, 4)
  | 6 => (⟨1, by decide⟩, ⟨1, by decide⟩, 4)
  | 7 => (⟨1, by decide⟩, ⟨2, by decide⟩, 12)
  | 8 => (⟨1, by decide⟩, ⟨3, by decide⟩, 12)
  | 9 => (⟨1, by decide⟩, ⟨4, by decide⟩, 12)
  | 10 => (⟨1, by decide⟩, ⟨5, by decide⟩, 12)
  | 11 => (⟨1, by decide⟩, ⟨10, by decide⟩, 4)
  | 12 => (⟨1, by decide⟩, ⟨11, by decide⟩, 4)
  | 13 => (⟨2, by decide⟩, ⟨0, by decide⟩, 6)
  | 14 => (⟨2, by decide⟩, ⟨1, by decide⟩, 12)
  | 15 => (⟨2, by decide⟩, ⟨2, by decide⟩, 6)
  | 16 => (⟨2, by decide⟩, ⟨4, by decide⟩, 12)
  | 17 => (⟨2, by decide⟩, ⟨5, by decide⟩, 24)
  | 18 => (⟨2, by decide⟩, ⟨6, by decide⟩, 12)
  | 19 => (⟨2, by decide⟩, ⟨8, by decide⟩, 6)
  | 20 => (⟨2, by decide⟩, ⟨9, by decide⟩, 12)
  | 21 => (⟨2, by decide⟩, ⟨10, by decide⟩, 6)
  | 22 => (⟨4, by decide⟩, ⟨0, by decide⟩, 4)
  | 23 => (⟨4, by decide⟩, ⟨1, by decide⟩, 12)
  | 24 => (⟨4, by decide⟩, ⟨2, by decide⟩, 12)
  | 25 => (⟨4, by decide⟩, ⟨4, by decide⟩, 4)
  | 26 => (⟨4, by decide⟩, ⟨8, by decide⟩, 12)
  | 27 => (⟨4, by decide⟩, ⟨9, by decide⟩, 12)
  | 28 => (⟨4, by decide⟩, ⟨10, by decide⟩, 4)
  | 29 => (⟨4, by decide⟩, ⟨14, by decide⟩, 4)
  | 30 => (⟨10, by decide⟩, ⟨0, by decide⟩, 1)
  | 31 => (⟨10, by decide⟩, ⟨1, by decide⟩, 4)
  | 32 => (⟨10, by decide⟩, ⟨2, by decide⟩, 6)
  | 33 => (⟨10, by decide⟩, ⟨4, by decide⟩, 4)
  | 34 => (⟨10, by decide⟩, ⟨10, by decide⟩, 1)
  | _ => (0, 0, 1)

def orbMap2Raw (v1 v2 : Fin 16) : Nat × Nat :=
  match v1.val with
  | 0 => match v2.val with | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (1, 6) | 4 => (3, 0) | 5 => (2, 8) | 6 => (1, 12) | 7 => (2, 2) | 8 => (2, 16) | 9 => (3, 3) | 10 => (4, 0) | 11 => (3, 9) | 12 => (3, 1) | 13 => (2, 10) | 14 => (1, 18) | 15 => (2, 4) | _ => (0, 0)
  | 1 => match v2.val with | 0 => (5, 0) | 1 => (6, 0) | 2 => (7, 0) | 3 => (8, 0) | 4 => (9, 0) | 5 => (10, 0) | 6 => (8, 2) | 7 => (7, 2) | 8 => (10, 3) | 9 => (9, 3) | 10 => (11, 0) | 11 => (12, 0) | 12 => (9, 1) | 13 => (10, 1) | 14 => (8, 4) | 15 => (7, 4) | _ => (0, 0)
  | 2 => match v2.val with | 0 => (13, 0) | 1 => (14, 0) | 2 => (15, 0) | 3 => (14, 6) | 4 => (16, 0) | 5 => (17, 0) | 6 => (18, 0) | 7 => (17, 6) | 8 => (19, 0) | 9 => (20, 0) | 10 => (21, 0) | 11 => (20, 6) | 12 => (16, 1) | 13 => (17, 1) | 14 => (18, 1) | 15 => (17, 7) | _ => (0, 0)
  | 3 => match v2.val with | 0 => (5, 6) | 1 => (8, 6) | 2 => (7, 6) | 3 => (6, 6) | 4 => (9, 6) | 5 => (7, 8) | 6 => (8, 8) | 7 => (10, 6) | 8 => (10, 9) | 9 => (12, 6) | 10 => (11, 6) | 11 => (9, 9) | 12 => (9, 7) | 13 => (7, 10) | 14 => (8, 10) | 15 => (10, 7) | _ => (0, 0)
  | 4 => match v2.val with | 0 => (22, 0) | 1 => (23, 0) | 2 => (24, 0) | 3 => (23, 6) | 4 => (25, 0) | 5 => (24, 8) | 6 => (23, 12) | 7 => (24, 2) | 8 => (26, 0) | 9 => (27, 0) | 10 => (28, 0) | 11 => (27, 6) | 12 => (27, 2) | 13 => (26, 2) | 14 => (29, 0) | 15 => (26, 8) | _ => (0, 0)
  | 5 => match v2.val with | 0 => (13, 8) | 1 => (18, 8) | 2 => (17, 12) | 3 => (14, 8) | 4 => (16, 8) | 5 => (15, 8) | 6 => (14, 12) | 7 => (17, 8) | 8 => (17, 9) | 9 => (20, 12) | 10 => (21, 8) | 11 => (16, 9) | 12 => (20, 8) | 13 => (17, 13) | 14 => (18, 9) | 15 => (19, 8) | _ => (0, 0)
  | 6 => match v2.val with | 0 => (5, 12) | 1 => (8, 14) | 2 => (10, 12) | 3 => (8, 12) | 4 => (9, 12) | 5 => (7, 12) | 6 => (6, 12) | 7 => (7, 14) | 8 => (7, 16) | 9 => (9, 15) | 10 => (11, 12) | 11 => (9, 13) | 12 => (12, 12) | 13 => (10, 13) | 14 => (8, 16) | 15 => (10, 15) | _ => (0, 0)
  | 7 => match v2.val with | 0 => (13, 2) | 1 => (14, 2) | 2 => (17, 14) | 3 => (18, 2) | 4 => (16, 2) | 5 => (17, 2) | 6 => (14, 14) | 7 => (15, 2) | 8 => (17, 3) | 9 => (16, 3) | 10 => (21, 2) | 11 => (20, 14) | 12 => (20, 2) | 13 => (19, 2) | 14 => (18, 3) | 15 => (17, 15) | _ => (0, 0)
  | 8 => match v2.val with | 0 => (13, 16) | 1 => (18, 16) | 2 => (19, 16) | 3 => (18, 17) | 4 => (20, 16) | 5 => (17, 19) | 6 => (14, 16) | 7 => (17, 18) | 8 => (15, 16) | 9 => (16, 16) | 10 => (21, 16) | 11 => (16, 17) | 12 => (20, 18) | 13 => (17, 17) | 14 => (14, 18) | 15 => (17, 16) | _ => (0, 0)
  | 9 => match v2.val with | 0 => (22, 3) | 1 => (23, 3) | 2 => (26, 16) | 3 => (29, 3) | 4 => (27, 4) | 5 => (26, 4) | 6 => (23, 15) | 7 => (24, 3) | 8 => (24, 16) | 9 => (25, 3) | 10 => (28, 3) | 11 => (27, 15) | 12 => (27, 3) | 13 => (26, 3) | 14 => (23, 18) | 15 => (24, 4) | _ => (0, 0)
  | 10 => match v2.val with | 0 => (30, 0) | 1 => (31, 0) | 2 => (32, 0) | 3 => (31, 6) | 4 => (33, 0) | 5 => (32, 8) | 6 => (31, 12) | 7 => (32, 2) | 8 => (32, 16) | 9 => (33, 3) | 10 => (34, 0) | 11 => (33, 9) | 12 => (33, 1) | 13 => (32, 10) | 14 => (31, 18) | 15 => (32, 4) | _ => (0, 0)
  | 11 => match v2.val with | 0 => (22, 9) | 1 => (29, 9) | 2 => (26, 17) | 3 => (23, 9) | 4 => (27, 10) | 5 => (24, 9) | 6 => (23, 13) | 7 => (26, 10) | 8 => (24, 17) | 9 => (27, 13) | 10 => (28, 9) | 11 => (25, 9) | 12 => (27, 9) | 13 => (24, 10) | 14 => (23, 19) | 15 => (26, 9) | _ => (0, 0)
  | 12 => match v2.val with | 0 => (22, 1) | 1 => (23, 1) | 2 => (24, 1) | 3 => (23, 7) | 4 => (27, 5) | 5 => (26, 5) | 6 => (29, 1) | 7 => (26, 11) | 8 => (26, 1) | 9 => (27, 1) | 10 => (28, 1) | 11 => (27, 7) | 12 => (25, 1) | 13 => (24, 11) | 14 => (23, 21) | 15 => (24, 5) | _ => (0, 0)
  | 13 => match v2.val with | 0 => (13, 10) | 1 => (18, 11) | 2 => (17, 21) | 3 => (14, 10) | 4 => (20, 10) | 5 => (17, 20) | 6 => (18, 10) | 7 => (19, 10) | 8 => (17, 10) | 9 => (20, 20) | 10 => (21, 10) | 11 => (16, 10) | 12 => (16, 11) | 13 => (15, 10) | 14 => (14, 20) | 15 => (17, 11) | _ => (0, 0)
  | 14 => match v2.val with | 0 => (5, 18) | 1 => (8, 22) | 2 => (10, 21) | 3 => (8, 20) | 4 => (12, 18) | 5 => (10, 19) | 6 => (8, 18) | 7 => (10, 18) | 8 => (7, 18) | 9 => (9, 18) | 10 => (11, 18) | 11 => (9, 19) | 12 => (9, 21) | 13 => (7, 20) | 14 => (6, 18) | 15 => (7, 22) | _ => (0, 0)
  | 15 => match v2.val with | 0 => (13, 4) | 1 => (14, 4) | 2 => (17, 23) | 3 => (18, 5) | 4 => (20, 4) | 5 => (19, 4) | 6 => (18, 4) | 7 => (17, 22) | 8 => (17, 4) | 9 => (16, 4) | 10 => (21, 4) | 11 => (20, 22) | 12 => (16, 5) | 13 => (17, 5) | 14 => (14, 22) | 15 => (15, 4) | _ => (0, 0)
  | _ => (0, 0)

lemma orbMap2Raw_fst_lt (v1 v2 : Fin 16) : (orbMap2Raw v1 v2).1 < 35 := by
  decide +revert

lemma orbMap2Raw_snd_lt (v1 v2 : Fin 16) : (orbMap2Raw v1 v2).2 < 24 := by
  decide +revert

/-- Map each `(v1, v2) : Fin 16 × Fin 16` to `(orbIdx : Fin 35, g : Fin 24)`. -/
def orbMap2 (v1 v2 : Fin 16) : Fin 35 × Fin 24 :=
  (⟨(orbMap2Raw v1 v2).1, orbMap2Raw_fst_lt v1 v2⟩,
   ⟨(orbMap2Raw v1 v2).2, orbMap2Raw_snd_lt v1 v2⟩)

lemma orbMap2_spec (v1 v2 : Fin 16) :
    aut4 (orbMap2 v1 v2).2 (orbs2Arr (orbMap2 v1 v2).1).1 = v1 ∧
    aut4 (orbMap2 v1 v2).2 (orbs2Arr (orbMap2 v1 v2).1).2.1 = v2 := by
  decide +revert

lemma orbMap2_card (idx : Fin 35) :
    (((Finset.univ : Finset (Fin 16 × Fin 16)).filter fun p => (orbMap2 p.1 p.2).1 = idx).card : Int) =
    (orbs2Arr idx).2.2 := by
  decide +revert

-- ============================================================================
-- 4. Master Equivalence Theorem: `baseGraphSum = coeff * eval2gWalsh`
-- ============================================================================

/-- Un-short-circuited 5-variable integer sum over `(v1, v2, v3, v4, v5) : Fin 16^5` with `v0 = 0`. -/
def innerPairSum (isRed : Bool) (eqM sM : Nat) (v1 v2 : Fin 16) : Int :=
  let e01 := mkFn isRed eqM sM 0;  let e02 := mkFn isRed eqM sM 1;  let e03 := mkFn isRed eqM sM 2
  let e04 := mkFn isRed eqM sM 3;  let e05 := mkFn isRed eqM sM 4;  let e12 := mkFn isRed eqM sM 5
  let e13 := mkFn isRed eqM sM 6;  let e14 := mkFn isRed eqM sM 7;  let e15 := mkFn isRed eqM sM 8
  let e23 := mkFn isRed eqM sM 9;  let e24 := mkFn isRed eqM sM 10; let e25 := mkFn isRed eqM sM 11
  let e34 := mkFn isRed eqM sM 12; let e35 := mkFn isRed eqM sM 13; let e45 := mkFn isRed eqM sM 14
  ∑ v3 : Fin 16, ∑ v4 : Fin 16, ∑ v5 : Fin 16,
    e01 v1.val * e02 v2.val * e03 v3.val * e04 v4.val * e05 v5.val *
    e12 (x16 v1.val v2.val) * e13 (x16 v1.val v3.val) * e14 (x16 v1.val v4.val) * e15 (x16 v1.val v5.val) *
    e23 (x16 v2.val v3.val) * e24 (x16 v2.val v4.val) * e25 (x16 v2.val v5.val) *
    e34 (x16 v3.val v4.val) * e35 (x16 v3.val v5.val) * e45 (x16 v4.val v5.val)

lemma innerPairSum_aut4 (isRed : Bool) (eqM sM : Nat) (g : Fin 24) (v1 v2 : Fin 16) :
    innerPairSum isRed eqM sM (aut4 g v1) (aut4 g v2) = innerPairSum isRed eqM sM v1 v2 := by
  unfold innerPairSum
  let e := aut4Equiv g
  refine Fintype.sum_equiv e.symm _ _ (fun v3 => ?_)
  refine Fintype.sum_equiv e.symm _ _ (fun v4 => ?_)
  refine Fintype.sum_equiv e.symm _ _ (fun v5 => ?_)
  have hv3 : v3 = aut4 g (e.symm v3) := (e.apply_symm_apply v3).symm
  have hv4 : v4 = aut4 g (e.symm v4) := (e.apply_symm_apply v4).symm
  have hv5 : v5 = aut4 g (e.symm v5) := (e.apply_symm_apply v5).symm
  conv_lhs => rw [hv3, hv4, hv5]
  simp only [x16_eq_xor16, ← aut4_linear, aut4_preserves_mkFn]

private lemma innerPairSum_eq_eval2gInner (isRed : Bool) (eqM sM : Nat)
    (v1 v2 : Fin 16) :
    eval2gInner isRed eqM sM v1.val v2.val = innerPairSum isRed eqM sM v1 v2 := by
  unfold eval2gInner innerPairSum
  dsimp only
  have hrhs :
      (∑ v3 : Fin 16, ∑ v4 : Fin 16, ∑ v5 : Fin 16,
        mkFn isRed eqM sM 0 v1.val * mkFn isRed eqM sM 1 v2.val * mkFn isRed eqM sM 2 v3.val *
        mkFn isRed eqM sM 3 v4.val * mkFn isRed eqM sM 4 v5.val *
        mkFn isRed eqM sM 5 (x16 v1.val v2.val) * mkFn isRed eqM sM 6 (x16 v1.val v3.val) *
        mkFn isRed eqM sM 7 (x16 v1.val v4.val) * mkFn isRed eqM sM 8 (x16 v1.val v5.val) *
        mkFn isRed eqM sM 9 (x16 v2.val v3.val) * mkFn isRed eqM sM 10 (x16 v2.val v4.val) *
        mkFn isRed eqM sM 11 (x16 v2.val v5.val) * mkFn isRed eqM sM 12 (x16 v3.val v4.val) *
        mkFn isRed eqM sM 13 (x16 v3.val v5.val) * mkFn isRed eqM sM 14 (x16 v4.val v5.val)) =
      ∑ v3 : Fin 16,
        (mkFn isRed eqM sM 0 v1.val * mkFn isRed eqM sM 1 v2.val * mkFn isRed eqM sM 5 (x16 v1.val v2.val) *
         mkFn isRed eqM sM 2 v3.val * mkFn isRed eqM sM 6 (x16 v1.val v3.val) * mkFn isRed eqM sM 9 (x16 v2.val v3.val)) *
        (∑ v4 : Fin 16, ∑ v5 : Fin 16,
          (mkFn isRed eqM sM 3 v4.val * mkFn isRed eqM sM 7 (x16 v1.val v4.val) *
           mkFn isRed eqM sM 10 (x16 v2.val v4.val) * mkFn isRed eqM sM 12 (x16 v3.val v4.val)) *
          (mkFn isRed eqM sM 4 v5.val * mkFn isRed eqM sM 8 (x16 v1.val v5.val) *
           mkFn isRed eqM sM 11 (x16 v2.val v5.val) * mkFn isRed eqM sM 13 (x16 v3.val v5.val)) *
          mkFn isRed eqM sM 14 (x16 v4.val v5.val)) := by
    apply Finset.sum_congr rfl; intro v3 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v4 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v5 _
    ring
  rw [hrhs]
  by_cases hw12 : (mkFn isRed eqM sM 0 v1.val * mkFn isRed eqM sM 1 v2.val *
      mkFn isRed eqM sM 5 (x16 v1.val v2.val) == 0) = true
  · rw [ite_eq_left hw12]
    have hw0 : mkFn isRed eqM sM 0 v1.val * mkFn isRed eqM sM 1 v2.val *
        mkFn isRed eqM sM 5 (x16 v1.val v2.val) = 0 := by simpa using hw12
    simp [hw0]
  · rw [ite_eq_right hw12, sum16_eq_fin16]
    apply Finset.sum_congr rfl; intro v3 _
    set w3 := mkFn isRed eqM sM 0 v1.val * mkFn isRed eqM sM 1 v2.val *
      mkFn isRed eqM sM 5 (x16 v1.val v2.val) * mkFn isRed eqM sM 2 v3.val *
      mkFn isRed eqM sM 6 (x16 v1.val v3.val) * mkFn isRed eqM sM 9 (x16 v2.val v3.val)
    set a : Nat → Int := fun v4 =>
      mkFn isRed eqM sM 3 v4 * mkFn isRed eqM sM 7 (x16 v1.val v4) *
      mkFn isRed eqM sM 10 (x16 v2.val v4) * mkFn isRed eqM sM 12 (x16 v3.val v4)
    set b : Nat → Int := fun v5 =>
      mkFn isRed eqM sM 4 v5 * mkFn isRed eqM sM 8 (x16 v1.val v5) *
      mkFn isRed eqM sM 11 (x16 v2.val v5) * mkFn isRed eqM sM 13 (x16 v3.val v5)
    by_cases hw3 : (w3 == 0) = true
    · rw [ite_eq_left hw3]
      have h0 : w3 = 0 := by simpa using hw3
      simp [h0]
    · rw [ite_eq_right hw3]
      have hbitOr : ((((eqM ||| sM) >>> 14) &&& 1) == 1) = (eqM.testBit 14 || sM.testBit 14) := by
        rw [bit_eq_testBit, Nat.testBit_or]
      have hbitE : (((eqM >>> 14) &&& 1) == 1) = eqM.testBit 14 := bit_eq_testBit eqM 14
      have hbitS : (((sM >>> 14) &&& 1) == 1) = sM.testBit 14 := bit_eq_testBit sM 14
      cases he14 : eqM.testBit 14 <;> cases hs14 : sM.testBit 14
      · -- neither eqM nor sM has bit 14 -> !has45 = true
        rw [hbitOr, he14, hs14]
        simp only [Bool.or_false, Bool.not_false, ↓reduceIte]
        have hfn14 : ∀ z : Nat, mkFn isRed eqM sM 14 z = 1 := fun z => by
          unfold mkFn; rw [hbitE, hbitS, he14, hs14]; rfl
        simp_rw [hfn14, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
        have hs4eq : sum16 a = ∑ v4 : Fin 16, a v4.val := sum16_eq_fin16 a
        have hs5eq : sum16 b = ∑ v5 : Fin 16, b v5.val := sum16_eq_fin16 b
        by_cases hs4 : (sum16 a == 0) = true
        · rw [ite_eq_left hs4]
          have h0 : sum16 a = 0 := beq_iff_eq.mp hs4
          change 0 = w3 * ((∑ v4 : Fin 16, a v4.val) * (∑ v5 : Fin 16, b v5.val))
          rw [← hs4eq, h0]; ring
        · rw [ite_eq_right hs4]
          change w3 * sum16 a * sum16 b = w3 * ((∑ v4 : Fin 16, a v4.val) * (∑ v5 : Fin 16, b v5.val))
          rw [← hs4eq, ← hs5eq]; ring
      · -- sM has bit 14, eqM doesn't -> has45 = true, fe45 = fwhtSgnQ
        rw [hbitOr, he14, hs14]
        simp only [Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply congrArg (w3 * ·)
        have hfe : ∀ k : Fin 16, mkFwht45 isRed eqM sM k.val = fwht16Spec (mkFn isRed eqM sM 14) k := by
          intro k
          unfold mkFwht45 mkFn
          rw [hbitE, hbitS, he14, hs14]
          exact fwhtSgnQ_eq k
        exact walsh16_eq_sum a b (mkFn isRed eqM sM 14) (mkFwht45 isRed eqM sM) hfe
      · -- eqM has bit 14, sM doesn't -> has45 = true, fe45 = fwhtWR4/WB4
        rw [hbitOr, he14, hs14]
        simp only [Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply congrArg (w3 * ·)
        have hfe : ∀ k : Fin 16, mkFwht45 isRed eqM sM k.val = fwht16Spec (mkFn isRed eqM sM 14) k := by
          intro k
          unfold mkFwht45 mkFn
          rw [hbitE, he14]
          cases isRed
          · exact fwhtWB4_eq k
          · exact fwhtWR4_eq k
        exact walsh16_eq_sum a b (mkFn isRed eqM sM 14) (mkFwht45 isRed eqM sM) hfe
      · -- both have bit 14 -> mkFn takes eqM branch, mkFwht45 takes eqM branch too!
        rw [hbitOr, he14, hs14]
        simp only [Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply congrArg (w3 * ·)
        have hfe : ∀ k : Fin 16, mkFwht45 isRed eqM sM k.val = fwht16Spec (mkFn isRed eqM sM 14) k := by
          intro k
          unfold mkFwht45 mkFn
          rw [hbitE, he14]
          cases isRed
          · exact fwhtWB4_eq k
          · exact fwhtWR4_eq k
        exact walsh16_eq_sum a b (mkFn isRed eqM sM 14) (mkFwht45 isRed eqM sM) hfe

lemma eval2gWalsh_eq_sum_innerPairSum (isRed : Bool) (eqM sM : Nat) :
    eval2gWalsh isRed eqM sM = ∑ v1 : Fin 16, ∑ v2 : Fin 16, innerPairSum isRed eqM sM v1 v2 := by
  have hgroup :
      (∑ v1 : Fin 16, ∑ v2 : Fin 16, innerPairSum isRed eqM sM v1 v2) =
      ∑ idx : Fin 35, (orbs2Arr idx).2.2 *
        innerPairSum isRed eqM sM (orbs2Arr idx).1 (orbs2Arr idx).2.1 := by
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin 16 × Fin 16 => (orbMap2 p.1 p.2).1)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro idx _
    have hconst : ∀ p ∈ (Finset.univ : Finset (Fin 16 × Fin 16)).filter (fun p => (orbMap2 p.1 p.2).1 = idx),
        innerPairSum isRed eqM sM p.1 p.2 =
        innerPairSum isRed eqM sM (orbs2Arr idx).1 (orbs2Arr idx).2.1 := by
      intro p hp
      have hidx : (orbMap2 p.1 p.2).1 = idx := (Finset.mem_filter.mp hp).2
      have hspec := orbMap2_spec p.1 p.2
      rw [hidx] at hspec
      have h1 := innerPairSum_aut4 isRed eqM sM (orbMap2 p.1 p.2).2 (orbs2Arr idx).1 (orbs2Arr idx).2.1
      rw [hspec.1, hspec.2] at h1
      exact h1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, orbMap2_card]
  rw [hgroup]
  have hstep : ∀ idx : Fin 35,
      innerPairSum isRed eqM sM (orbs2Arr idx).1 (orbs2Arr idx).2.1 =
      eval2gInner isRed eqM sM (orbs2Arr idx).1.val (orbs2Arr idx).2.1.val := fun idx =>
    (innerPairSum_eq_eval2gInner isRed eqM sM _ _).symm
  simp_rw [hstep]
  have hfold : ∀ (l : List (Nat × Nat × Int)) (acc : Int) (f : Nat → Nat → Int),
      (l.foldl (fun a (v1, v2, mult) =>
        let s3 := f v1 v2
        if s3 == 0 then a else a + mult * s3) acc) =
      acc + (l.map fun (v1, v2, mult) => mult * f v1 v2).sum := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons hd tl ih =>
      rcases hd with ⟨v1, v2, mult⟩
      intro acc f
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases h0 : (f v1 v2 == 0) = true
      · rw [ite_eq_left h0]
        have hf0 : f v1 v2 = 0 := by simpa using h0
        rw [hf0]; ring
      · rw [ite_eq_right h0]; ring
  unfold eval2gWalsh
  rw [hfold orbs2 0 (eval2gInner isRed eqM sM), zero_add]
  have horbs : orbs2 = (List.finRange 35).map (fun i => ((orbs2Arr i).1.val, (orbs2Arr i).2.1.val, (orbs2Arr i).2.2)) := by
    decide
  rw [horbs, List.map_map, Fin.sum_univ_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rfl

/-- Master Bridge Theorem connecting the exact rational `Fin 6 → Fin 16` base graph sum
    directly to `eval2gWalsh`! -/
theorem baseGraphSum_eq_eval2gWalsh (c : Bool) (eqM sM : Nat)
    (hdisj : ∀ k : Fin 15, ¬(((eqM >>> k.val) &&& 1) == 1 ∧ ((sM >>> k.val) &&& 1) == 1)) :
    (∑ v : Fin 6 → Fin 16,
      (∏ e ∈ maskToEdges sM, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
      (∏ e ∈ maskToEdges eqM, Wbase4 c (xor16 (v e.1) (v e.2)))) =
    ((16 : ℚ) * (if c then (-1 : ℚ) ^ (maskToEdges sM).card else 1) /
      (113 : ℚ) ^ (maskToEdges eqM).card) *
    (eval2gWalsh c eqM sM : ℚ) := by
  have h16 := sum_v_fix_v0 c (maskToEdges sM) ∅ (maskToEdges eqM)
    (Finset.empty_subset _) (fun i => rfl)
  simp only [Finset.prod_empty, mul_one] at h16
  rw [h16]
  have hterm : ∀ v5 : Fin 5 → Fin 16,
      let v : Fin 6 → Fin 16 := consZero16 v5
      (∏ e ∈ maskToEdges sM, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
      (∏ e ∈ maskToEdges eqM, Wbase4 c (xor16 (v e.1) (v e.2))) =
      ((if c then (-1 : ℚ) ^ (maskToEdges sM).card else 1) / (113 : ℚ) ^ (maskToEdges eqM).card) *
      ((∏ k : Fin 15, mkFn c eqM sM k.val (xor16 (v (edgeAt k).1) (v (edgeAt k).2)).val : Int) : ℚ) := by
    intro v5
    dsimp only
    set v : Fin 6 → Fin 16 := consZero16 v5
    have hS : (∏ e ∈ maskToEdges sM, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) =
        (if c then (-1 : ℚ) ^ (maskToEdges sM).card else 1) *
        ((∏ e ∈ maskToEdges sM, sgnQInt (xor16 (v e.1) (v e.2)).val : Int) : ℚ) := by
      have hpoint : ∀ e ∈ maskToEdges sM,
          sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2)))) =
          (if c then (-1 : ℚ) else 1) * (sgnQInt (xor16 (v e.1) (v e.2)).val : ℚ) := by
        intro e _
        rw [← sgnQColorInt_cast]
        unfold sgnQColorInt
        cases c <;> simp
      rw [Finset.prod_congr rfl hpoint, Finset.prod_mul_distrib, Finset.prod_const]
      push_cast
      cases c <;> simp
    have hE : (∏ e ∈ maskToEdges eqM, Wbase4 c (xor16 (v e.1) (v e.2))) =
        ((∏ e ∈ maskToEdges eqM, if c then wr4 (xor16 (v e.1) (v e.2)).val else wb4 (xor16 (v e.1) (v e.2)).val : Int) : ℚ) /
        (113 : ℚ) ^ (maskToEdges eqM).card := by
      simp_rw [wbase4_eq_int, Finset.prod_div_distrib, Finset.prod_const]
      push_cast; rfl
    rw [hS, hE]
    have hprodInt :
        (∏ e ∈ maskToEdges sM, sgnQInt (xor16 (v e.1) (v e.2)).val) *
        (∏ e ∈ maskToEdges eqM, if c then wr4 (xor16 (v e.1) (v e.2)).val else wb4 (xor16 (v e.1) (v e.2)).val) =
        ∏ k : Fin 15, mkFn c eqM sM k.val (xor16 (v (edgeAt k).1) (v (edgeAt k).2)).val := by
      rw [prod_maskToEdges, prod_maskToEdges, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro k _
      unfold mkFn
      by_cases he : (((eqM >>> k.val) &&& 1) == 1) = true
      · have hs : ¬(((sM >>> k.val) &&& 1) == 1) = true := fun h => hdisj k ⟨he, h⟩
        rw [ite_eq_right hs, ite_eq_left he, ite_eq_left he, one_mul]
        cases c <;> rfl
      · by_cases hs : (((sM >>> k.val) &&& 1) == 1) = true
        · rw [ite_eq_left hs, ite_eq_right he, ite_eq_right he, ite_eq_left hs, mul_one]
        · rw [ite_eq_right hs, ite_eq_right he, ite_eq_right he, ite_eq_right hs, mul_one]
    have hq :
        ((if c then (-1 : ℚ) ^ (maskToEdges sM).card else 1) *
          ((∏ e ∈ maskToEdges sM, sgnQInt (xor16 (v e.1) (v e.2)).val : Int) : ℚ)) *
        (((∏ e ∈ maskToEdges eqM, if c then wr4 (xor16 (v e.1) (v e.2)).val else wb4 (xor16 (v e.1) (v e.2)).val : Int) : ℚ) /
          (113 : ℚ) ^ (maskToEdges eqM).card) =
        ((if c then (-1 : ℚ) ^ (maskToEdges sM).card else 1) / (113 : ℚ) ^ (maskToEdges eqM).card) *
        ((((∏ e ∈ maskToEdges sM, sgnQInt (xor16 (v e.1) (v e.2)).val) *
           (∏ e ∈ maskToEdges eqM, if c then wr4 (xor16 (v e.1) (v e.2)).val else wb4 (xor16 (v e.1) (v e.2)).val) : Int) : ℚ)) := by
      push_cast; ring
    rw [hq, hprodInt]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc]
  have hcoeff :
      (16 : ℚ) * ((if c then (-1 : ℚ) ^ (maskToEdges sM).card else 1) / (113 : ℚ) ^ (maskToEdges eqM).card) =
      (16 : ℚ) * (if c then (-1 : ℚ) ^ (maskToEdges sM).card else 1) / (113 : ℚ) ^ (maskToEdges eqM).card := by ring
  rw [hcoeff]
  congr 1
  norm_cast
  rw [eval2gWalsh_eq_sum_innerPairSum c eqM sM]
  let e5 : (Fin 5 → Fin 16) ≃ Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
    { toFun := fun f => (f 0, f 1, f 2, f 3, f 4)
      invFun := fun ⟨a, b, c, d, e⟩ i =>
        match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c, d, e⟩ => rfl }
  rw [Fintype.sum_equiv e5 _ (fun p =>
      let v1 := p.1; let v2 := p.2.1; let v3 := p.2.2.1; let v4 := p.2.2.2.1; let v5 := p.2.2.2.2
      mkFn c eqM sM 0 v1.val * mkFn c eqM sM 1 v2.val * mkFn c eqM sM 2 v3.val *
      mkFn c eqM sM 3 v4.val * mkFn c eqM sM 4 v5.val *
      mkFn c eqM sM 5 (x16 v1.val v2.val) * mkFn c eqM sM 6 (x16 v1.val v3.val) *
      mkFn c eqM sM 7 (x16 v1.val v4.val) * mkFn c eqM sM 8 (x16 v1.val v5.val) *
      mkFn c eqM sM 9 (x16 v2.val v3.val) * mkFn c eqM sM 10 (x16 v2.val v4.val) *
      mkFn c eqM sM 11 (x16 v2.val v5.val) * mkFn c eqM sM 12 (x16 v3.val v4.val) *
      mkFn c eqM sM 13 (x16 v3.val v5.val) * mkFn c eqM sM 14 (x16 v4.val v5.val))]
  · simp only [Fintype.sum_prod_type]
    rfl
  · intro f
    have h0x : ∀ x : Fin 16, xor16 0 x = x := by decide
    have hfr15 : List.finRange 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
    rw [Fin.prod_univ_def, hfr15]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hc0 : consZero16 f 0 = 0 := rfl
    have hc1 : consZero16 f 1 = f 0 := rfl
    have hc2 : consZero16 f 2 = f 1 := rfl
    have hc3 : consZero16 f 3 = f 2 := rfl
    have hc4 : consZero16 f 4 = f 3 := rfl
    have hc5 : consZero16 f 5 = f 4 := rfl
    change
      mkFn c eqM sM 0 (xor16 (consZero16 f 0) (consZero16 f 1)).val *
      (mkFn c eqM sM 1 (xor16 (consZero16 f 0) (consZero16 f 2)).val *
      (mkFn c eqM sM 2 (xor16 (consZero16 f 0) (consZero16 f 3)).val *
      (mkFn c eqM sM 3 (xor16 (consZero16 f 0) (consZero16 f 4)).val *
      (mkFn c eqM sM 4 (xor16 (consZero16 f 0) (consZero16 f 5)).val *
      (mkFn c eqM sM 5 (xor16 (consZero16 f 1) (consZero16 f 2)).val *
      (mkFn c eqM sM 6 (xor16 (consZero16 f 1) (consZero16 f 3)).val *
      (mkFn c eqM sM 7 (xor16 (consZero16 f 1) (consZero16 f 4)).val *
      (mkFn c eqM sM 8 (xor16 (consZero16 f 1) (consZero16 f 5)).val *
      (mkFn c eqM sM 9 (xor16 (consZero16 f 2) (consZero16 f 3)).val *
      (mkFn c eqM sM 10 (xor16 (consZero16 f 2) (consZero16 f 4)).val *
      (mkFn c eqM sM 11 (xor16 (consZero16 f 2) (consZero16 f 5)).val *
      (mkFn c eqM sM 12 (xor16 (consZero16 f 3) (consZero16 f 4)).val *
      (mkFn c eqM sM 13 (xor16 (consZero16 f 3) (consZero16 f 5)).val *
      mkFn c eqM sM 14 (xor16 (consZero16 f 4) (consZero16 f 5)).val))))))))))))) = _
    rw [hc0, hc1, hc2, hc3, hc4, hc5]
    simp only [h0x, x16_eq_xor16, e5, Equiv.coe_fn_mk]
    ring

end QuenchCerts
