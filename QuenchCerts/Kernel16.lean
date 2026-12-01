module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import QuenchCerts.GraphonDef
public import QuenchCerts.Witness89c
public import QuenchCerts.Algebra89c

/-
  QuenchCerts/Kernel16.lean — Fast kernel-reducible XOR/Walsh primitives on Fin 16 and
  exact symmetry-invariance theorems (S_6 vertex relabeling, w-translation, GL(3,2),
  v-translation with explicit bilinear gauge4, and Walsh-Hadamard Parseval on Fin 16).

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section


namespace QuenchCerts

open Finset BigOperators

-- ============================================================================
-- 1. O(1) match-table XOR on 0..15 and integer edge weights
-- ============================================================================

/-- O(1) kernel match-table XOR on `0..15` (avoids slow recursive `Nat.bitwise`). -/
def x16 (a b : Nat) : Nat :=
  match a with
  | 0 => match b with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 15 | _ => 0
  | 1 => match b with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10 | 12 => 13 | 13 => 12 | 14 => 15 | 15 => 14 | _ => 0
  | 2 => match b with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5 | 8 => 10 | 9 => 11 | 10 => 8 | 11 => 9 | 12 => 14 | 13 => 15 | 14 => 12 | 15 => 13 | _ => 0
  | 3 => match b with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 7 | 5 => 6 | 6 => 5 | 7 => 4 | 8 => 11 | 9 => 10 | 10 => 9 | 11 => 8 | 12 => 15 | 13 => 14 | 14 => 13 | 15 => 12 | _ => 0
  | 4 => match b with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 12 | 9 => 13 | 10 => 14 | 11 => 15 | 12 => 8 | 13 => 9 | 14 => 10 | 15 => 11 | _ => 0
  | 5 => match b with | 0 => 5 | 1 => 4 | 2 => 7 | 3 => 6 | 4 => 1 | 5 => 0 | 6 => 3 | 7 => 2 | 8 => 13 | 9 => 12 | 10 => 15 | 11 => 14 | 12 => 9 | 13 => 8 | 14 => 11 | 15 => 10 | _ => 0
  | 6 => match b with | 0 => 6 | 1 => 7 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 0 | 7 => 1 | 8 => 14 | 9 => 15 | 10 => 12 | 11 => 13 | 12 => 10 | 13 => 11 | 14 => 8 | 15 => 9 | _ => 0
  | 7 => match b with | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 1 | 7 => 0 | 8 => 15 | 9 => 14 | 10 => 13 | 11 => 12 | 12 => 11 | 13 => 10 | 14 => 9 | 15 => 8 | _ => 0
  | 8 => match b with | 0 => 8 | 1 => 9 | 2 => 10 | 3 => 11 | 4 => 12 | 5 => 13 | 6 => 14 | 7 => 15 | 8 => 0 | 9 => 1 | 10 => 2 | 11 => 3 | 12 => 4 | 13 => 5 | 14 => 6 | 15 => 7 | _ => 0
  | 9 => match b with | 0 => 9 | 1 => 8 | 2 => 11 | 3 => 10 | 4 => 13 | 5 => 12 | 6 => 15 | 7 => 14 | 8 => 1 | 9 => 0 | 10 => 3 | 11 => 2 | 12 => 5 | 13 => 4 | 14 => 7 | 15 => 6 | _ => 0
  | 10 => match b with | 0 => 10 | 1 => 11 | 2 => 8 | 3 => 9 | 4 => 14 | 5 => 15 | 6 => 12 | 7 => 13 | 8 => 2 | 9 => 3 | 10 => 0 | 11 => 1 | 12 => 6 | 13 => 7 | 14 => 4 | 15 => 5 | _ => 0
  | 11 => match b with | 0 => 11 | 1 => 10 | 2 => 9 | 3 => 8 | 4 => 15 | 5 => 14 | 6 => 13 | 7 => 12 | 8 => 3 | 9 => 2 | 10 => 1 | 11 => 0 | 12 => 7 | 13 => 6 | 14 => 5 | 15 => 4 | _ => 0
  | 12 => match b with | 0 => 12 | 1 => 13 | 2 => 14 | 3 => 15 | 4 => 8 | 5 => 9 | 6 => 10 | 7 => 11 | 8 => 4 | 9 => 5 | 10 => 6 | 11 => 7 | 12 => 0 | 13 => 1 | 14 => 2 | 15 => 3 | _ => 0
  | 13 => match b with | 0 => 13 | 1 => 12 | 2 => 15 | 3 => 14 | 4 => 9 | 5 => 8 | 6 => 11 | 7 => 10 | 8 => 5 | 9 => 4 | 10 => 7 | 11 => 6 | 12 => 1 | 13 => 0 | 14 => 3 | 15 => 2 | _ => 0
  | 14 => match b with | 0 => 14 | 1 => 15 | 2 => 12 | 3 => 13 | 4 => 10 | 5 => 11 | 6 => 8 | 7 => 9 | 8 => 6 | 9 => 7 | 10 => 4 | 11 => 5 | 12 => 2 | 13 => 3 | 14 => 0 | 15 => 1 | _ => 0
  | 15 => match b with | 0 => 15 | 1 => 14 | 2 => 13 | 3 => 12 | 4 => 11 | 5 => 10 | 6 => 9 | 7 => 8 | 8 => 7 | 9 => 6 | 10 => 5 | 11 => 4 | 12 => 3 | 13 => 2 | 14 => 1 | 15 => 0 | _ => 0
  | _ => 0

lemma x16_eq_xor16 (a b : Fin 16) : x16 a.val b.val = (xor16 a b).val := by
  decide +revert

/-- Scaled red base weight `113 * Wbase4 true`. -/
def wr4 : Nat → Int
  | 1 | 3 | 6 | 14 => 81
  | 2 | 5 | 7 | 8 | 13 | 15 => 113
  | _ => 0

/-- Scaled blue base weight `113 * Wbase4 false`. -/
def wb4 : Nat → Int
  | 1 | 3 | 6 | 14 => 32
  | 0 | 4 | 9 | 10 | 11 | 12 => 113
  | _ => 0

/-- `sgnQ (Q4 v)` as an integer (`-1` if `Q4 v = true`, else `1`). -/
def sgnQInt : Nat → Int
  | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 13 | 14 | 15 => -1
  | _ => 1

/-- `sgnQ (xor c (Q4 v))` as an integer (`-sgnQInt` when `c = true`, `+sgnQInt` when `c = false`). -/
def sgnQColorInt (c : Bool) (v : Nat) : Int :=
  if c then -sgnQInt v else sgnQInt v

private lemma q4_tbl (v : Fin 16) :
    Q4 v = (match v.val with | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 13 | 14 | 15 => true | _ => false) := by
  decide +revert

private lemma f4_tbl (v : Fin 16) :
    F4 v = (match v.val with | 1 | 3 | 6 | 14 => true | _ => false) := by
  decide +revert

lemma wr4_cast (v : Fin 16) : (wr4 v.val : ℚ) / 113 = Wbase4 true v := by
  fin_cases v <;> norm_num [wr4, Wbase4, q4_tbl, f4_tbl]

lemma wb4_cast (v : Fin 16) : (wb4 v.val : ℚ) / 113 = Wbase4 false v := by
  fin_cases v <;> norm_num [wb4, Wbase4, q4_tbl, f4_tbl]

lemma wbase4_eq_int (c : Bool) (v : Fin 16) :
    Wbase4 c v = ((if c then wr4 v.val else wb4 v.val : Int) : ℚ) / 113 := by
  cases c
  · simp [wb4_cast]
  · simp [wr4_cast]

lemma sgnQColorInt_cast (c : Bool) (v : Fin 16) :
    (sgnQColorInt c v.val : ℚ) = sgnQ (xor c (Q4 v)) := by
  cases c <;> fin_cases v <;> norm_num [sgnQColorInt, sgnQInt, sgnQ, q4_tbl]

/-- Unrolled 16-element sum helper. -/
lemma sum_fin16 {α : Type*} [AddCommMonoid α] (f : Fin 16 → α) :
    (∑ i : Fin 16, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp [Fin.sum_univ_succ, add_assoc]

@[inline] def sum16 (f : Nat → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

lemma sum16_eq_fin16 (f : Nat → Int) : sum16 f = ∑ i : Fin 16, f i.val := by
  rw [sum_fin16]; rfl

-- ============================================================================
-- 2. Exact 16-point Walsh-Hadamard Parseval Identity
-- ============================================================================

/-- 4-bit inner product `⟨k, x⟩ mod 2` on `Fin 16 = F_2^4`. -/
def dot4 (k x : Fin 16) : Bool :=
  (((k.val % 2) * (x.val % 2) +
    ((k.val / 2) % 2) * ((x.val / 2) % 2) +
    ((k.val / 4) % 2) * ((x.val / 4) % 2) +
    ((k.val / 8) % 2) * ((x.val / 8) % 2)) % 2) == 1

/-- Character `(-1)^⟨k, x⟩` on `Fin 16`. -/
def sgnDot4 (k x : Fin 16) : Int :=
  if dot4 k x then -1 else 1

lemma sgnDot4_xor (k x y : Fin 16) : sgnDot4 k (xor16 x y) = sgnDot4 k x * sgnDot4 k y := by
  decide +revert

lemma sum_sgnDot4 (w : Fin 16) :
    (∑ k : Fin 16, sgnDot4 k w) = if w = 0 then 16 else 0 := by
  fin_cases w <;> simp [sum_fin16, sgnDot4, dot4]

/-- Specification of the 16-point Walsh-Hadamard transform `fwht16Spec f k = ∑_x f(x) (-1)^⟨k,x⟩`. -/
def fwht16Spec (f : Nat → Int) (k : Fin 16) : Int :=
  ∑ x : Fin 16, f x.val * sgnDot4 k x

/-- Precomputed FWHT of `wr4`. -/
def fwhtWR4 : Nat → Int
  | 0 => 1002 | 1 | 4 | 10 | 11 | 14 | 15 => -226
  | 2 | 3 | 9 | 13 => -162 | 5 => 354 | _ => 162

/-- Precomputed FWHT of `wb4`. -/
def fwhtWB4 : Nat → Int
  | 0 => 806 | 1 | 4 | 10 | 11 | 14 | 15 => 226
  | 2 | 3 | 9 | 13 => 162 | 5 => -354 | _ => -162

/-- Precomputed FWHT of `sgnQInt`. -/
def fwhtSgnQ : Nat → Int
  | 0 | 5 | 6 | 7 | 8 | 12 => -4 | _ => 4

lemma fwhtWR4_eq (k : Fin 16) : fwhtWR4 k.val = fwht16Spec wr4 k := by
  fin_cases k <;> simp [fwhtWR4, fwht16Spec, sum_fin16, wr4, sgnDot4, dot4]

lemma fwhtWB4_eq (k : Fin 16) : fwhtWB4 k.val = fwht16Spec wb4 k := by
  fin_cases k <;> simp [fwhtWB4, fwht16Spec, sum_fin16, wb4, sgnDot4, dot4]

lemma fwhtSgnQ_eq (k : Fin 16) : fwhtSgnQ k.val = fwht16Spec sgnQInt k := by
  fin_cases k <;> simp [fwhtSgnQ, fwht16Spec, sum_fin16, sgnQInt, sgnDot4, dot4]

/-- Unrolled 4-stage FWHT butterfly output for `a` at index `k`. -/
def fwhtButterfly (a : Nat → Int) :
    (Int × Int × Int × Int) × (Int × Int × Int × Int) ×
    (Int × Int × Int × Int) × (Int × Int × Int × Int) :=
  let a0 := a 0; let a1 := a 1; let a2 := a 2; let a3 := a 3
  let a4 := a 4; let a5 := a 5; let a6 := a 6; let a7 := a 7
  let a8 := a 8; let a9 := a 9; let a10 := a 10; let a11 := a 11
  let a12 := a 12; let a13 := a 13; let a14 := a 14; let a15 := a 15
  let x0 := a0+a1; let x1 := a0-a1; let x2 := a2+a3; let x3 := a2-a3
  let x4 := a4+a5; let x5 := a4-a5; let x6 := a6+a7; let x7 := a6-a7
  let x8 := a8+a9; let x9 := a8-a9; let x10 := a10+a11; let x11 := a10-a11
  let x12 := a12+a13; let x13 := a12-a13; let x14 := a14+a15; let x15 := a14-a15
  let y0 := x0+x2; let y1 := x1+x3; let y2 := x0-x2; let y3 := x1-x3
  let y4 := x4+x6; let y5 := x5+x7; let y6 := x4-x6; let y7 := x5-x7
  let y8 := x8+x10; let y9 := x9+x11; let y10 := x8-x10; let y11 := x9-x11
  let y12 := x12+x14; let y13 := x13+x15; let y14 := x12-x14; let y15 := x13-x15
  let z0 := y0+y4; let z1 := y1+y5; let z2 := y2+y6; let z3 := y3+y7
  let z4 := y0-y4; let z5 := y1-y5; let z6 := y2-y6; let z7 := y3-y7
  let z8 := y8+y12; let z9 := y9+y13; let z10 := y10+y14; let z11 := y11+y15
  let z12 := y8-y12; let z13 := y9-y13; let z14 := y10-y14; let z15 := y11-y15
  ((z0+z8, z1+z9, z2+z10, z3+z11),
   (z4+z12, z5+z13, z6+z14, z7+z15),
   (z0-z8, z1-z9, z2-z10, z3-z11),
   (z4-z12, z5-z13, z6-z14, z7-z15))

private lemma fwhtButterfly_eq (a : Nat → Int) :
    fwhtButterfly a =
      ((fwht16Spec a 0, fwht16Spec a 1, fwht16Spec a 2, fwht16Spec a 3),
       (fwht16Spec a 4, fwht16Spec a 5, fwht16Spec a 6, fwht16Spec a 7),
       (fwht16Spec a 8, fwht16Spec a 9, fwht16Spec a 10, fwht16Spec a 11),
       (fwht16Spec a 12, fwht16Spec a 13, fwht16Spec a 14, fwht16Spec a 15)) := by
  unfold fwhtButterfly fwht16Spec
  simp only [sum_fin16, sgnDot4, dot4]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    (Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      (Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
        (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))) <;>
    (norm_num; ring)

/-- Fast unrolled 16-point Walsh bilinear form:
    `walsh16 a b fe = ∑_{x,y : Fin 16} a(x) * b(y) * e(x ⊕ y)` when `fe = fwht16Spec e`. -/
@[inline] def walsh16 (a b : Nat → Int) (fe : Nat → Int) : Int :=
  let ((ah0, ah1, ah2, ah3), (ah4, ah5, ah6, ah7),
       (ah8, ah9, ah10, ah11), (ah12, ah13, ah14, ah15)) := fwhtButterfly a
  let ((bh0, bh1, bh2, bh3), (bh4, bh5, bh6, bh7),
       (bh8, bh9, bh10, bh11), (bh12, bh13, bh14, bh15)) := fwhtButterfly b
  (ah0*bh0*fe 0 + ah1*bh1*fe 1 + ah2*bh2*fe 2 + ah3*bh3*fe 3 +
   ah4*bh4*fe 4 + ah5*bh5*fe 5 + ah6*bh6*fe 6 + ah7*bh7*fe 7 +
   ah8*bh8*fe 8 + ah9*bh9*fe 9 + ah10*bh10*fe 10 + ah11*bh11*fe 11 +
   ah12*bh12*fe 12 + ah13*bh13*fe 13 + ah14*bh14*fe 14 + ah15*bh15*fe 15) / 16

/-- Exact Parseval identity for `walsh16` on `Fin 16`! -/
theorem walsh16_eq_sum (a b e fe : Nat → Int)
    (hfe : ∀ k : Fin 16, fe k.val = fwht16Spec e k) :
    walsh16 a b fe = ∑ x : Fin 16, ∑ y : Fin 16, a x.val * b y.val * e (x16 x.val y.val) := by
  unfold walsh16
  rw [fwhtButterfly_eq a, fwhtButterfly_eq b]
  dsimp only
  have hnum :
      fwht16Spec a 0 * fwht16Spec b 0 * fe 0 + fwht16Spec a 1 * fwht16Spec b 1 * fe 1 +
      fwht16Spec a 2 * fwht16Spec b 2 * fe 2 + fwht16Spec a 3 * fwht16Spec b 3 * fe 3 +
      fwht16Spec a 4 * fwht16Spec b 4 * fe 4 + fwht16Spec a 5 * fwht16Spec b 5 * fe 5 +
      fwht16Spec a 6 * fwht16Spec b 6 * fe 6 + fwht16Spec a 7 * fwht16Spec b 7 * fe 7 +
      fwht16Spec a 8 * fwht16Spec b 8 * fe 8 + fwht16Spec a 9 * fwht16Spec b 9 * fe 9 +
      fwht16Spec a 10 * fwht16Spec b 10 * fe 10 + fwht16Spec a 11 * fwht16Spec b 11 * fe 11 +
      fwht16Spec a 12 * fwht16Spec b 12 * fe 12 + fwht16Spec a 13 * fwht16Spec b 13 * fe 13 +
      fwht16Spec a 14 * fwht16Spec b 14 * fe 14 + fwht16Spec a 15 * fwht16Spec b 15 * fe 15 =
      ∑ k : Fin 16, fwht16Spec a k * fwht16Spec b k * fwht16Spec e k := by
    rw [sum_fin16]
    have h0 : fe 0 = fwht16Spec e 0 := hfe 0
    have h1 : fe 1 = fwht16Spec e 1 := hfe 1
    have h2 : fe 2 = fwht16Spec e 2 := hfe 2
    have h3 : fe 3 = fwht16Spec e 3 := hfe 3
    have h4 : fe 4 = fwht16Spec e 4 := hfe 4
    have h5 : fe 5 = fwht16Spec e 5 := hfe 5
    have h6 : fe 6 = fwht16Spec e 6 := hfe 6
    have h7 : fe 7 = fwht16Spec e 7 := hfe 7
    have h8 : fe 8 = fwht16Spec e 8 := hfe 8
    have h9 : fe 9 = fwht16Spec e 9 := hfe 9
    have h10 : fe 10 = fwht16Spec e 10 := hfe 10
    have h11 : fe 11 = fwht16Spec e 11 := hfe 11
    have h12 : fe 12 = fwht16Spec e 12 := hfe 12
    have h13 : fe 13 = fwht16Spec e 13 := hfe 13
    have h14 : fe 14 = fwht16Spec e 14 := hfe 14
    have h15 : fe 15 = fwht16Spec e 15 := hfe 15
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  rw [hnum]
  have hparseval :
      (∑ k : Fin 16, fwht16Spec a k * fwht16Spec b k * fwht16Spec e k) =
      16 * ∑ x : Fin 16, ∑ y : Fin 16, a x.val * b y.val * e (x16 x.val y.val) := by
    have hexp : ∀ k : Fin 16,
        fwht16Spec a k * fwht16Spec b k * fwht16Spec e k =
        ∑ x : Fin 16, ∑ y : Fin 16, ∑ z : Fin 16,
          (a x.val * b y.val * e z.val) * sgnDot4 k (xor16 (xor16 x y) z) := by
      intro k
      unfold fwht16Spec
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _
      rw [sgnDot4_xor, sgnDot4_xor]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have h1 : ∀ x : Fin 16,
        (∑ k : Fin 16, ∑ y : Fin 16, ∑ z : Fin 16,
          a x.val * b y.val * e z.val * sgnDot4 k (xor16 (xor16 x y) z)) =
        ∑ y : Fin 16, ∑ z : Fin 16,
          a x.val * b y.val * e z.val * (∑ k : Fin 16, sgnDot4 k (xor16 (xor16 x y) z)) := by
      intro x
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      rw [← Finset.mul_sum]
    simp_rw [h1, sum_sgnDot4]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    have hz : ∀ z : Fin 16,
        (a x.val * b y.val * e z.val * if xor16 (xor16 x y) z = 0 then (16 : Int) else 0) =
        if z = xor16 x y then 16 * (a x.val * b y.val * e (xor16 x y).val) else 0 := by
      intro z
      have hiff : xor16 (xor16 x y) z = 0 ↔ z = xor16 x y := by
        have h : ∀ u v : Fin 16, xor16 u v = 0 ↔ v = u := by decide
        exact h (xor16 x y) z
      by_cases h : z = xor16 x y
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h]; ring
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]; ring
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, x16_eq_xor16]
  rw [hparseval]
  exact Int.mul_ediv_cancel_left _ (by decide)

-- ============================================================================
-- 3. Exact Bilinear Gauge for v-Translation Invariance on Eulerian Subgraphs
-- ============================================================================

/-- Explicit bilinear gauge `gauge4(t, v) = t₁(v₀⊕v₁) ⊕ (t₂⊕t₃)v₂ ⊕ t₃v₃` on `Fin 16`. -/
def gauge4 (t v : Fin 16) : Bool :=
  let t1 := ((t.val >>> 1) &&& 1) != 0
  let t2 := ((t.val >>> 2) &&& 1) != 0
  let t3 := ((t.val >>> 3) &&& 1) != 0
  let v0 := (v.val &&& 1) != 0
  let v1 := ((v.val >>> 1) &&& 1) != 0
  let v2 := ((v.val >>> 2) &&& 1) != 0
  let v3 := ((v.val >>> 3) &&& 1) != 0
  xor (xor (t1 && xor v0 v1) (xor t2 t3 && v2)) (t3 && v3)

lemma psi4_translate_gauge4 (t v1 v2 : Fin 16) (hF : F4 (xor16 v1 v2) = true) :
    psi4 (xor16 v1 t) (xor16 v1 v2) =
      xor (psi4 v1 (xor16 v1 v2)) (xor (gauge4 t v1) (gauge4 t v2)) := by
  revert hF; revert v2; revert v1; revert t; decide

lemma xor16_translate_cancel (v1 v2 t : Fin 16) :
    xor16 (xor16 v1 t) (xor16 v2 t) = xor16 v1 v2 := by
  decide +revert

lemma D4_translate (c : Bool) (t v1 v2 : Fin 16) :
    D4 c (xor16 v1 t) (xor16 v2 t) =
      sgnQ (xor (gauge4 t v1) (gauge4 t v2)) * D4 c v1 v2 := by
  unfold D4
  dsimp only
  rw [xor16_translate_cancel v1 v2 t]
  by_cases hF : F4 (xor16 v1 v2) = true
  · rw [ite_eq_left hF, ite_eq_left hF, psi4_translate_gauge4 t v1 v2 hF, sgnQ_xor]
    ring
  · rw [ite_eq_right hF, ite_eq_right hF, mul_zero]

/-- For ANY Eulerian subgraph `H ⊆ edgeFinset 6`, `∏ e ∈ H, D4 c (v e.1 ⊕ t) (v e.2 ⊕ t)`
    is IDENTICAL to `∏ e ∈ H, D4 c (v e.1) (v e.2)`! -/
theorem prod_D4_translate (c : Bool) (t : Fin 16) (v : Fin 6 → Fin 16)
    (H : Finset (Fin 6 × Fin 6)) (hH : H ⊆ edgeFinset 6) (hE : isEuler H) :
    (∏ e ∈ H, D4 c (xor16 (v e.1) t) (xor16 (v e.2) t)) =
      ∏ e ∈ H, D4 c (v e.1) (v e.2) := by
  have h1 : ∀ e ∈ H,
      D4 c (xor16 (v e.1) t) (xor16 (v e.2) t) =
      sgnQ (xor (gauge4 t (v e.1)) (gauge4 t (v e.2))) * D4 c (v e.1) (v e.2) :=
    fun e _ => D4_translate c t (v e.1) (v e.2)
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
  have hg : (∏ e ∈ H, sgnQ (xor (gauge4 t (v e.1)) (gauge4 t (v e.2)))) = 1 := by
    have hprod : ∀ H0 : Finset (Fin 6 × Fin 6), H0 ⊆ edgeFinset 6 →
        (∏ e ∈ H0, sgnQ (xor (gauge4 t (v e.1)) (gauge4 t (v e.2)))) =
        ∏ i : Fin 6, sgnQ (gauge4 t (v i) && degOdd H0 i) := by
      intro H0 hH0
      induction H0 using Finset.induction_on with
      | empty => simp [degOdd, sgnQ]
      | @insert e H' he ih =>
        have heE : e ∈ edgeFinset 6 := hH0 (Finset.mem_insert_self e H')
        have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp heE).2
        have hH'' : H' ⊆ edgeFinset 6 := Finset.Subset.trans (Finset.subset_insert e H') hH0
        rw [Finset.prod_insert he, ih hH'']
        have hR : (∏ i : Fin 6, sgnQ (gauge4 t (v i) && degOdd (insert e H') i)) =
            (∏ i : Fin 6, sgnQ (gauge4 t (v i) && decide (e.1 = i ∨ e.2 = i))) *
            (∏ i : Fin 6, sgnQ (gauge4 t (v i) && degOdd H' i)) := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro i _
          have hdeg : degOdd (insert e H') i = xor (decide (e.1 = i ∨ e.2 = i)) (degOdd H' i) := by
            unfold degOdd; exact Finset.fold_insert he
          have hand :
              (gauge4 t (v i) && xor (decide (e.1 = i ∨ e.2 = i)) (degOdd H' i)) =
              xor (gauge4 t (v i) && decide (e.1 = i ∨ e.2 = i)) (gauge4 t (v i) && degOdd H' i) := by
            cases gauge4 t (v i) <;> cases decide (e.1 = i ∨ e.2 = i) <;> cases degOdd H' i <;> rfl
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
    rw [hprod H hH]
    have hall : ∀ i : Fin 6, sgnQ (gauge4 t (v i) && degOdd H i) = 1 := fun i => by
      simp [hE i, sgnQ]
    simp [hall]
  rw [hg, one_mul]

/-- Prepend `0 : Fin 16` to a 5-tuple `Fin 5 → Fin 16`. -/
def consZero16 (v5 : Fin 5 → Fin 16) : Fin 6 → Fin 16 :=
  Fin.cons (α := fun _ => Fin 16) 0 v5

/-- Fixing `v 0 = 0` pulls out an exact factor of `16` for ANY `(S, H, E)` with Eulerian `H`! -/
theorem sum_v_fix_v0 (c : Bool) (S H E : Finset (Fin 6 × Fin 6))
    (hH : H ⊆ edgeFinset 6) (hEul : isEuler H) :
    (∑ v : Fin 6 → Fin 16,
      (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
      (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ E, Wbase4 c (xor16 (v e.1) (v e.2)))) =
    16 * ∑ v5 : Fin 5 → Fin 16,
      let v : Fin 6 → Fin 16 := consZero16 v5
      (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
      (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ E, Wbase4 c (xor16 (v e.1) (v e.2))) := by
  have h0x : ∀ x : Fin 16, xor16 0 x = x := by decide
  have hxx : ∀ a b : Fin 16, xor16 (xor16 a b) b = a := by decide
  let eSplit : (Fin 6 → Fin 16) ≃ Fin 16 × (Fin 5 → Fin 16) :=
    { toFun := fun v => (v 0, fun i : Fin 5 => xor16 (v i.succ) (v 0))
      invFun := fun p => fun i => xor16 (consZero16 p.2 i) p.1
      left_inv := fun v => by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [consZero16, h0x]
        · intro j
          simp only [consZero16, Fin.cons_succ]
          exact hxx (v j.succ) (v 0)
      right_inv := fun ⟨t, v5⟩ => by
        apply Prod.ext
        · simp [consZero16, h0x]
        · funext j
          simp only [consZero16, Fin.cons_zero, Fin.cons_succ, h0x]
          exact hxx (v5 j) t }
  rw [Fintype.sum_equiv eSplit _ (fun p =>
      let v : Fin 6 → Fin 16 := consZero16 p.2
      (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
      (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ E, Wbase4 c (xor16 (v e.1) (v e.2))))]
  · rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, Finset.card_univ]
  · intro v
    have hvt : v = fun i => xor16 (consZero16 (fun j : Fin 5 => xor16 (v j.succ) (v 0)) i) (v 0) :=
      (eSplit.left_inv v).symm
    conv_lhs => rw [hvt]
    dsimp only [eSplit, Equiv.coe_fn_mk]
    simp_rw [xor16_translate_cancel]
    rw [prod_D4_translate c (v 0) _ H hH hEul]

-- ============================================================================
-- 4. Exact S_6 Vertex-Relabeling Invariance on Edge Finsets
-- ============================================================================

/-- Canonical ordered edge `{a, b}` (`a ≠ b`). -/
def mkEdge (a b : Fin 6) : Fin 6 × Fin 6 :=
  if a < b then (a, b) else (b, a)

/-- Image of an edge set under vertex permutation `σ : Equiv.Perm (Fin 6)`. -/
def permEdges (σ : Equiv.Perm (Fin 6)) (S : Finset (Fin 6 × Fin 6)) : Finset (Fin 6 × Fin 6) :=
  S.image (fun e => mkEdge (σ e.1) (σ e.2))

lemma mkEdge_mem_edgeFinset {a b : Fin 6} (h : a ≠ b) : mkEdge a b ∈ edgeFinset 6 := by
  unfold mkEdge edgeFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hlt
  · exact hlt
  · exact lt_of_le_of_ne (le_of_not_gt hlt) h.symm

lemma permEdges_subset_edgeFinset (σ : Equiv.Perm (Fin 6)) {S : Finset (Fin 6 × Fin 6)}
    (hS : S ⊆ edgeFinset 6) : permEdges σ S ⊆ edgeFinset 6 := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
  have hlt : e0.1 < e0.2 := (Finset.mem_filter.mp (hS he0)).2
  exact mkEdge_mem_edgeFinset (fun h => ne_of_lt hlt (σ.injective h))

lemma mkEdge_injOn (σ : Equiv.Perm (Fin 6)) :
    Set.InjOn (fun e : Fin 6 × Fin 6 => mkEdge (σ e.1) (σ e.2)) (edgeFinset 6 : Set (Fin 6 × Fin 6)) := by
  intro e1 he1 e2 he2 heq
  have h1 : e1.1 < e1.2 := (Finset.mem_filter.mp he1).2
  have h2 : e2.1 < e2.2 := (Finset.mem_filter.mp he2).2
  dsimp only [mkEdge] at heq
  split_ifs at heq with ha hb hb
  · have hfst := σ.injective (congrArg Prod.fst heq)
    have hsnd := σ.injective (congrArg Prod.snd heq)
    exact Prod.ext hfst hsnd
  · have hfst := σ.injective (congrArg Prod.fst heq)
    have hsnd := σ.injective (congrArg Prod.snd heq)
    omega
  · have hfst := σ.injective (congrArg Prod.fst heq)
    have hsnd := σ.injective (congrArg Prod.snd heq)
    omega
  · have hfst := σ.injective (congrArg Prod.fst heq)
    have hsnd := σ.injective (congrArg Prod.snd heq)
    exact Prod.ext hsnd hfst

lemma permEdges_card (σ : Equiv.Perm (Fin 6)) {S : Finset (Fin 6 × Fin 6)}
    (hS : S ⊆ edgeFinset 6) : (permEdges σ S).card = S.card :=
  Finset.card_image_of_injOn ((mkEdge_injOn σ).mono hS)

private lemma mkEdge_symm_cancel (σ : Equiv.Perm (Fin 6)) {e : Fin 6 × Fin 6} (hlt : e.1 < e.2) :
    mkEdge (σ.symm (mkEdge (σ e.1) (σ e.2)).1) (σ.symm (mkEdge (σ e.1) (σ e.2)).2) = e := by
  have hnot : ¬ e.2 < e.1 := not_lt_of_gt hlt
  by_cases h : σ e.1 < σ e.2
  · simp [mkEdge, h, hlt]
  · simp [mkEdge, h, hnot]

private lemma mkEdge_apply_symm_cancel (σ : Equiv.Perm (Fin 6)) {e : Fin 6 × Fin 6} (hlt : e.1 < e.2) :
    mkEdge (σ (mkEdge (σ.symm e.1) (σ.symm e.2)).1) (σ (mkEdge (σ.symm e.1) (σ.symm e.2)).2) = e := by
  have hnot : ¬ e.2 < e.1 := not_lt_of_gt hlt
  by_cases h : σ.symm e.1 < σ.symm e.2
  · simp [mkEdge, h, hlt]
  · simp [mkEdge, h, hnot]

lemma permEdges_inv (σ : Equiv.Perm (Fin 6)) {S : Finset (Fin 6 × Fin 6)}
    (hS : S ⊆ edgeFinset 6) : permEdges σ.symm (permEdges σ S) = S := by
  ext e
  simp only [permEdges, Finset.mem_image]
  constructor
  · rintro ⟨e1, ⟨e0, he0, rfl⟩, rfl⟩
    have hlt : e0.1 < e0.2 := (Finset.mem_filter.mp (hS he0)).2
    rwa [mkEdge_symm_cancel σ hlt]
  · intro he
    refine ⟨mkEdge (σ e.1) (σ e.2), ⟨e, he, rfl⟩, ?_⟩
    exact mkEdge_symm_cancel σ (Finset.mem_filter.mp (hS he)).2

lemma prod_permEdges_symm {α : Type*} [CommMonoid α] (σ : Equiv.Perm (Fin 6))
    {S : Finset (Fin 6 × Fin 6)} (hS : S ⊆ edgeFinset 6)
    (g : Fin 6 → Fin 6 → α) (hg : ∀ a b, g a b = g b a) :
    (∏ e ∈ permEdges σ S, g e.1 e.2) = ∏ e ∈ S, g (σ e.1) (σ e.2) := by
  unfold permEdges
  rw [Finset.prod_image ((mkEdge_injOn σ).mono hS)]
  apply Finset.prod_congr rfl
  intro e _
  unfold mkEdge
  split_ifs
  · rfl
  · exact hg _ _

lemma permEdges_E_eq (σ : Equiv.Perm (Fin 6)) (w : Fin 6 → Fin 8) :
    permEdges σ (E_eq w) = E_eq (w ∘ σ.symm) := by
  ext e
  simp only [permEdges, E_eq, Finset.mem_image, Finset.mem_filter, Function.comp_apply]
  constructor
  · rintro ⟨e0, ⟨he0, hw0⟩, rfl⟩
    have hlt : e0.1 < e0.2 := (Finset.mem_filter.mp he0).2
    refine ⟨mkEdge_mem_edgeFinset (fun h => ne_of_lt hlt (σ.injective h)), ?_⟩
    unfold mkEdge
    split_ifs <;> simp [hw0]
  · rintro ⟨he, hw⟩
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    refine ⟨mkEdge (σ.symm e.1) (σ.symm e.2), ?_, mkEdge_apply_symm_cancel σ hlt⟩
    refine ⟨mkEdge_mem_edgeFinset (fun h => ne_of_lt hlt (σ.symm.injective h)), ?_⟩
    unfold mkEdge
    split_ifs <;> simp [hw]

lemma permEdges_E_nz (σ : Equiv.Perm (Fin 6)) (w : Fin 6 → Fin 8) :
    permEdges σ (E_nz w) = E_nz (w ∘ σ.symm) := by
  ext e
  simp only [permEdges, E_nz, Finset.mem_image, Finset.mem_filter, Function.comp_apply]
  constructor
  · rintro ⟨e0, ⟨he0, hw0⟩, rfl⟩
    have hlt : e0.1 < e0.2 := (Finset.mem_filter.mp he0).2
    refine ⟨mkEdge_mem_edgeFinset (fun h => ne_of_lt hlt (σ.injective h)), ?_⟩
    unfold mkEdge
    split_ifs <;> simp [hw0, Ne.symm]
  · rintro ⟨he, hw⟩
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    refine ⟨mkEdge (σ.symm e.1) (σ.symm e.2), ?_, mkEdge_apply_symm_cancel σ hlt⟩
    refine ⟨mkEdge_mem_edgeFinset (fun h => ne_of_lt hlt (σ.symm.injective h)), ?_⟩
    unfold mkEdge
    split_ifs <;> simp [hw, Ne.symm]

lemma permEdges_sdiff (σ : Equiv.Perm (Fin 6)) {A B : Finset (Fin 6 × Fin 6)}
    (hA : A ⊆ edgeFinset 6) (hB : B ⊆ edgeFinset 6) :
    permEdges σ (A \ B) = permEdges σ A \ permEdges σ B := by
  ext e
  simp only [permEdges, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨e0, ⟨heA, heB⟩, rfl⟩
    refine ⟨⟨e0, heA, rfl⟩, ?_⟩
    rintro ⟨e1, he1B, heq⟩
    have hEq := mkEdge_injOn σ (hB he1B) (hA heA) heq
    exact heB (hEq ▸ he1B)
  · rintro ⟨⟨e0, heA, rfl⟩, hnot⟩
    refine ⟨e0, ⟨heA, ?_⟩, rfl⟩
    intro heB
    exact hnot ⟨e0, heB, rfl⟩

lemma xiW_permEdges (σ : Equiv.Perm (Fin 6)) (w : Fin 6 → Fin 8)
    {S : Finset (Fin 6 × Fin 6)} (hS : S ⊆ edgeFinset 6) (i : Fin 6) :
    xiW (w ∘ σ.symm) (permEdges σ S) (σ i) = xiW w S i := by
  induction S using Finset.induction_on with
  | empty => simp [permEdges, xiW]
  | @insert e S' he ih =>
    have heE : e ∈ edgeFinset 6 := hS (Finset.mem_insert_self e S')
    have hS' : S' ⊆ edgeFinset 6 := Finset.Subset.trans (Finset.subset_insert e S') hS
    have hpermIns : permEdges σ (insert e S') = insert (mkEdge (σ e.1) (σ e.2)) (permEdges σ S') := by
      simp [permEdges]
    have hnotmem : mkEdge (σ e.1) (σ e.2) ∉ permEdges σ S' := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨e', he', heq⟩
      have hEq := mkEdge_injOn σ (hS' he') heE heq
      exact he (hEq ▸ he')
    rw [hpermIns]
    unfold xiW
    rw [Finset.fold_insert hnotmem, Finset.fold_insert he]
    have ih' := ih hS'
    unfold xiW at ih'
    rw [ih']
    apply congrArg (xor8 · _)
    have hcond :
        ((mkEdge (σ e.1) (σ e.2)).1 = σ i ∨ (mkEdge (σ e.1) (σ e.2)).2 = σ i) ↔
        (e.1 = i ∨ e.2 = i) := by
      unfold mkEdge
      split_ifs <;> simp [σ.injective.eq_iff, or_comm]
    have hval :
        xor8 ((w ∘ σ.symm) (mkEdge (σ e.1) (σ e.2)).1) ((w ∘ σ.symm) (mkEdge (σ e.1) (σ e.2)).2) =
        xor8 (w e.1) (w e.2) := by
      unfold mkEdge
      split_ifs <;> simp [xor8_comm]
    by_cases h : e.1 = i ∨ e.2 = i
    · rw [ite_eq_left (hcond.mpr h), ite_eq_left h, hval]
    · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

lemma isCoker_permEdges (σ : Equiv.Perm (Fin 6)) (w : Fin 6 → Fin 8)
    {S : Finset (Fin 6 × Fin 6)} (hS : S ⊆ edgeFinset 6) :
    isCoker (w ∘ σ.symm) (permEdges σ S) ↔ isCoker w S := by
  unfold isCoker
  constructor
  · intro h i
    rw [← xiW_permEdges σ w hS i]
    exact h (σ i)
  · intro h j
    have hj : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
    rw [hj, xiW_permEdges σ w hS (σ.symm j)]
    exact h (σ.symm j)

lemma degOdd_permEdges (σ : Equiv.Perm (Fin 6)) {H : Finset (Fin 6 × Fin 6)}
    (hH : H ⊆ edgeFinset 6) (i : Fin 6) :
    degOdd (permEdges σ H) (σ i) = degOdd H i := by
  induction H using Finset.induction_on with
  | empty => simp [permEdges, degOdd]
  | @insert e H' he ih =>
    have heE : e ∈ edgeFinset 6 := hH (Finset.mem_insert_self e H')
    have hH' : H' ⊆ edgeFinset 6 := Finset.Subset.trans (Finset.subset_insert e H') hH
    have hpermIns : permEdges σ (insert e H') = insert (mkEdge (σ e.1) (σ e.2)) (permEdges σ H') := by
      simp [permEdges]
    have hnotmem : mkEdge (σ e.1) (σ e.2) ∉ permEdges σ H' := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨e', he', heq⟩
      have hEq := mkEdge_injOn σ (hH' he') heE heq
      exact he (hEq ▸ he')
    rw [hpermIns]
    unfold degOdd
    rw [Finset.fold_insert hnotmem, Finset.fold_insert he]
    have ih' := ih hH'
    unfold degOdd at ih'
    rw [ih']
    apply congrArg (xor · _)
    have hcond :
        ((mkEdge (σ e.1) (σ e.2)).1 = σ i ∨ (mkEdge (σ e.1) (σ e.2)).2 = σ i) ↔
        (e.1 = i ∨ e.2 = i) := by
      unfold mkEdge
      split_ifs <;> simp [σ.injective.eq_iff, or_comm]
    by_cases h : e.1 = i ∨ e.2 = i
    · simp [h, hcond.mpr h]
    · simp [h, mt hcond.mp h]

lemma isEuler_permEdges (σ : Equiv.Perm (Fin 6)) {H : Finset (Fin 6 × Fin 6)}
    (hH : H ⊆ edgeFinset 6) : isEuler (permEdges σ H) ↔ isEuler H := by
  unfold isEuler
  constructor
  · intro h i
    rw [← degOdd_permEdges σ hH i]
    exact h (σ i)
  · intro h j
    have hj : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
    rw [hj, degOdd_permEdges σ hH (σ.symm j)]
    exact h (σ.symm j)

/-- Exact `S_6`-invariance of the `v`-sum for ANY triple `(S, H, E) ⊆ edgeFinset 6`! -/
theorem sum_v_permEdges (c : Bool) (σ : Equiv.Perm (Fin 6))
    {S H E : Finset (Fin 6 × Fin 6)}
    (hS : S ⊆ edgeFinset 6) (hH : H ⊆ edgeFinset 6) (hE : E ⊆ edgeFinset 6) :
    (∑ v : Fin 6 → Fin 16,
      (∏ e ∈ permEdges σ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
      (∏ e ∈ permEdges σ H, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ permEdges σ E, Wbase4 c (xor16 (v e.1) (v e.2)))) =
    ∑ v : Fin 6 → Fin 16,
      (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
      (∏ e ∈ H, D4 c (v e.1) (v e.2)) *
      (∏ e ∈ E, Wbase4 c (xor16 (v e.1) (v e.2))) := by
  let eP : (Fin 6 → Fin 16) ≃ (Fin 6 → Fin 16) := Equiv.arrowCongr σ (Equiv.refl _)
  refine Fintype.sum_equiv eP.symm _ _ (fun v => ?_)
  have h1 := prod_permEdges_symm σ hS (fun a b => sgnQ (xor c (Q4 (xor16 (v a) (v b)))))
    (fun a b => by rw [xor16_comm])
  have h2 := prod_permEdges_symm σ hH (fun a b => D4 c (v a) (v b))
    (fun a b => D4_symm c (v a) (v b))
  have h3 := prod_permEdges_symm σ hE (fun a b => Wbase4 c (xor16 (v a) (v b)))
    (fun a b => by rw [xor16_comm])
  rw [h1, h2, h3]
  rfl

-- ============================================================================
-- 5. Exact w-Translation and GL(3, 2) Invariance on Fin 8
-- ============================================================================

/-- `w`-translation preserves `E_eq`, `E_nz`, and `isCoker`. -/
lemma xor8_translate_cancel (w1 w2 t : Fin 8) : xor8 (xor8 w1 t) (xor8 w2 t) = xor8 w1 w2 := by
  decide +revert

lemma E_eq_translate (w : Fin 6 → Fin 8) (t : Fin 8) :
    E_eq (fun i => xor8 (w i) t) = E_eq w := by
  ext e
  simp only [E_eq, Finset.mem_filter]
  have hinj : ∀ a b : Fin 8, xor8 a t = xor8 b t ↔ a = b := by
    revert t; decide
  simp [hinj]

lemma E_nz_translate (w : Fin 6 → Fin 8) (t : Fin 8) :
    E_nz (fun i => xor8 (w i) t) = E_nz w := by
  ext e
  simp only [E_nz, Finset.mem_filter]
  have hinj : ∀ a b : Fin 8, xor8 a t = xor8 b t ↔ a = b := by
    revert t; decide
  simp [hinj]

lemma xiW_translate (w : Fin 6 → Fin 8) (t : Fin 8) (S : Finset (Fin 6 × Fin 6)) (i : Fin 6) :
    xiW (fun j => xor8 (w j) t) S i = xiW w S i := by
  unfold xiW
  simp_rw [xor8_translate_cancel]

lemma isCoker_translate (w : Fin 6 → Fin 8) (t : Fin 8) (S : Finset (Fin 6 × Fin 6)) :
    isCoker (fun j => xor8 (w j) t) S ↔ isCoker w S := by
  unfold isCoker
  simp_rw [xiW_translate]

/-- Any linear bijection `L : Fin 8 → Fin 8` (`L (a ⊕ b) = L a ⊕ L b` and `L` injective)
    preserves `E_eq`, `E_nz`, and `isCoker`! -/
lemma E_eq_linear (L : Fin 8 → Fin 8) (hInj : Function.Injective L) (w : Fin 6 → Fin 8) :
    E_eq (L ∘ w) = E_eq w := by
  ext e; simp [E_eq, hInj.eq_iff]

lemma E_nz_linear (L : Fin 8 → Fin 8) (hInj : Function.Injective L) (w : Fin 6 → Fin 8) :
    E_nz (L ∘ w) = E_nz w := by
  ext e; simp [E_nz, hInj.eq_iff]

lemma xiW_linear (L : Fin 8 → Fin 8) (hLin : ∀ a b, L (xor8 a b) = xor8 (L a) (L b))
    (h0 : L 0 = 0) (w : Fin 6 → Fin 8) (S : Finset (Fin 6 × Fin 6)) (i : Fin 6) :
    xiW (L ∘ w) S i = L (xiW w S i) := by
  induction S using Finset.induction_on with
  | empty => simp [xiW, h0]
  | @insert e S' he ih =>
    unfold xiW at ih ⊢
    rw [Finset.fold_insert he, Finset.fold_insert he, ih, hLin]
    apply congrArg (xor8 · _)
    split_ifs
    · exact (hLin _ _).symm
    · exact h0.symm

lemma isCoker_linear (L : Fin 8 → Fin 8) (hLin : ∀ a b, L (xor8 a b) = xor8 (L a) (L b))
    (hInj : Function.Injective L) (h0 : L 0 = 0)
    (w : Fin 6 → Fin 8) (S : Finset (Fin 6 × Fin 6)) :
    isCoker (L ∘ w) S ↔ isCoker w S := by
  unfold isCoker
  have hzero : ∀ x : Fin 8, L x = 0 ↔ x = 0 := fun x => by
    conv_lhs => rw [← h0]
    exact hInj.eq_iff
  simp_rw [xiW_linear L hLin h0, hzero]

end QuenchCerts
