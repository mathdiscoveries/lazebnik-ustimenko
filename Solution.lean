/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.SetTheory.Cardinal.Finite
import LazebnikUstimenko

/-!
# Palomar Solution: Cycles and Exact Girths in Lazebnik–Ustimenko Graphs `D(k, q)`

Discharges all 38 theorems in `Challenge.lean` (`LazebnikUstimenkoChallenge`)
from `LazebnikUstimenko`, with zero `sorry`, zero `native_decide`, and standard
axioms only (`propext`, `Quot.sound`, `Classical.choice`). Thirty-seven theorems
are proved unconditionally; `R19_4_2_exact_table_from_bfs` (Theorem 11(b)) is
proved conditionally from its five atomic external-search lower-bound hypotheses
in `R19_4_2_BFSLowerBounds`.
-/

@[expose] public section

namespace LazebnikUstimenkoChallenge

abbrev Vertex (k : ℕ) (F : Type*) := (Fin k → F) ⊕ (Fin k → F)

def rhsD {k : ℕ} {F : Type*} [CommRing F] (p l : Fin k → F) (j : Fin k) : F :=
  if h0 : 0 < k then
    if _h1 : j.val = 1 then
      p ⟨0, h0⟩ * l ⟨0, h0⟩
    else if h2 : j.val = 2 then
      p ⟨0, h0⟩ * l ⟨1, Nat.lt_trans Nat.one_lt_two (h2 ▸ j.isLt)⟩
    else if _h3 : 3 ≤ j.val then
      if (j.val + 1) % 4 = 0 ∨ (j.val + 1) % 4 = 1 then
        p ⟨j.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le j.val 2) j.isLt⟩ * l ⟨0, h0⟩
      else
        p ⟨0, h0⟩ * l ⟨j.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le j.val 2) j.isLt⟩
    else
      0
  else
    0

def PLAdj (k : ℕ) (F : Type*) [CommRing F] (p l : Fin k → F) : Prop :=
  ∀ (j : Fin k), 1 ≤ j.val → p j + l j = rhsD p l j

def AdjD (k : ℕ) (F : Type*) [CommRing F] : Vertex k F → Vertex k F → Prop
  | Sum.inl p, Sum.inr l => PLAdj k F p l
  | Sum.inr l, Sum.inl p => PLAdj k F p l
  | _, _ => False

def DGraph (k : ℕ) (F : Type*) [CommRing F] : SimpleGraph (Vertex k F) where
  Adj := AdjD k F
  symm := ⟨fun u v h => match u, v, h with
    | Sum.inl _, Sum.inr _, h => h
    | Sum.inr _, Sum.inl _, h => h⟩
  loopless := ⟨fun u h => match u, h with
    | Sum.inl _, h => h
    | Sum.inr _, h => h⟩

def rhsDOrig {k : ℕ} {F : Type*} [CommRing F] (p l : Fin k → F) (j : Fin k) : F :=
  if h0 : 0 < k then
    if _h1 : j.val = 1 then
      p ⟨0, h0⟩ * l ⟨0, h0⟩
    else if h2 : j.val = 2 then
      p ⟨0, h0⟩ * l ⟨1, Nat.lt_trans Nat.one_lt_two (h2 ▸ j.isLt)⟩
    else if _h3 : 3 ≤ j.val then
      if (j.val + 1) % 4 = 0 ∨ (j.val + 1) % 4 = 1 then
        -(p ⟨j.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le j.val 2) j.isLt⟩ * l ⟨0, h0⟩)
      else
        p ⟨0, h0⟩ * l ⟨j.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le j.val 2) j.isLt⟩
    else
      0
  else
    0

def PLAdjOrig (k : ℕ) (F : Type*) [CommRing F] (p l : Fin k → F) : Prop :=
  ∀ (j : Fin k), 1 ≤ j.val → p j + l j = rhsDOrig p l j

def AdjDOrig (k : ℕ) (F : Type*) [CommRing F] : Vertex k F → Vertex k F → Prop
  | Sum.inl p, Sum.inr l => PLAdjOrig k F p l
  | Sum.inr l, Sum.inl p => PLAdjOrig k F p l
  | _, _ => False

def DGraphOrig (k : ℕ) (F : Type*) [CommRing F] : SimpleGraph (Vertex k F) where
  Adj := AdjDOrig k F
  symm := ⟨fun u v h => match u, v, h with
    | Sum.inl _, Sum.inr _, h => h
    | Sum.inr _, Sum.inl _, h => h⟩
  loopless := ⟨fun u h => match u, h with
    | Sum.inl _, h => h
    | Sum.inr _, h => h⟩

def signFactor (F : Type*) [CommRing F] (j : ℕ) : F :=
  (-1 : F) ^ ((j + 1) / 4)

def signFlipVec {k : ℕ} {F : Type*} [CommRing F] (v : Fin k → F) : Fin k → F :=
  fun j => signFactor F j.val * v j

def HasCycleOfLen {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (hm : 3 ≤ m) (v : Fin m → V), Function.Injective v ∧
    ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm)⟩)

def GirthAtMost {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ r, 3 ≤ r ∧ r ≤ m ∧ HasCycleOfLen G r

def GirthAtLeast {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ r, 3 ≤ r → r < m → ¬ HasCycleOfLen G r

def HasExactGirth {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  GirthAtLeast G m ∧ HasCycleOfLen G m

def Admissible {F : Type*} [Field F] (c : F) : Prop :=
  c ≠ 0 ∧ c ≠ 1 ∧ c + 1 ≠ 0 ∧ c ^ 2 + 2 * c - 1 ≠ 0

def stepLineCoord {k : ℕ} {F : Type*} [CommRing F] (p : Fin k → F) (x : F) :
    ∀ j : ℕ, j < k → F
  | 0, _ => x
  | 1, hk => p ⟨0, Nat.lt_trans Nat.zero_lt_one hk⟩ * x - p ⟨1, hk⟩
  | 2, hk =>
    p ⟨0, Nat.lt_trans Nat.zero_lt_two hk⟩ *
      stepLineCoord p x 1 (Nat.lt_trans Nat.one_lt_two hk) - p ⟨2, hk⟩
  | j + 3, hk =>
    if ((j + 3) + 1) % 4 = 0 ∨ ((j + 3) + 1) % 4 = 1 then
      p ⟨j + 1, Nat.lt_trans (Nat.add_lt_add_left (Nat.lt_succ_of_lt Nat.one_lt_two) j) hk⟩ * x -
        p ⟨j + 3, hk⟩
    else
      p ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hk⟩ *
        stepLineCoord p x (j + 1)
          (Nat.lt_trans (Nat.add_lt_add_left (Nat.lt_succ_of_lt Nat.one_lt_two) j) hk) -
        p ⟨j + 3, hk⟩

def stepLine {k : ℕ} {F : Type*} [CommRing F] (p : Fin k → F) (x : F) : Fin k → F :=
  fun j => stepLineCoord p x j.val j.isLt

def stepPointCoord {k : ℕ} {F : Type*} [CommRing F] (l : Fin k → F) (x : F) :
    ∀ j : ℕ, j < k → F
  | 0, _ => x
  | 1, hk => x * l ⟨0, Nat.lt_trans Nat.zero_lt_one hk⟩ - l ⟨1, hk⟩
  | 2, hk => x * l ⟨1, Nat.lt_trans Nat.one_lt_two hk⟩ - l ⟨2, hk⟩
  | j + 3, hk =>
    if ((j + 3) + 1) % 4 = 0 ∨ ((j + 3) + 1) % 4 = 1 then
      stepPointCoord l x (j + 1)
          (Nat.lt_trans (Nat.add_lt_add_left (Nat.lt_succ_of_lt Nat.one_lt_two) j) hk) *
        l ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hk⟩ - l ⟨j + 3, hk⟩
    else
      x * l ⟨j + 1, Nat.lt_trans (Nat.add_lt_add_left (Nat.lt_succ_of_lt Nat.one_lt_two) j) hk⟩ -
        l ⟨j + 3, hk⟩

def stepPoint {k : ℕ} {F : Type*} [CommRing F] (l : Fin k → F) (x : F) : Fin k → F :=
  fun j => stepPointCoord l x j.val j.isLt

def stepLineInfR {R : Type*} [CommRing R] (p : ℕ → R) (x : R) : ℕ → R
  | 0 => x
  | 1 => p 0 * x - p 1
  | 2 => p 0 * stepLineInfR p x 1 - p 2
  | j + 3 =>
    if (j + 4) % 4 = 0 ∨ (j + 4) % 4 = 1 then
      p (j + 1) * x - p (j + 3)
    else
      p 0 * stepLineInfR p x (j + 1) - p (j + 3)

def stepPointInfR {R : Type*} [CommRing R] (l : ℕ → R) (x : R) : ℕ → R
  | 0 => x
  | 1 => x * l 0 - l 1
  | 2 => x * l 1 - l 2
  | j + 3 =>
    if (j + 4) % 4 = 0 ∨ (j + 4) % 4 = 1 then
      stepPointInfR l x (j + 1) * l 0 - l (j + 3)
    else
      x * l (j + 1) - l (j + 3)

def walkPairInf {R : Type*} [CommRing R] (ω : List R) : ℕ → (ℕ → R) × (ℕ → R)
  | 0 => (0, 0)
  | t + 1 =>
    let cur := walkPairInf ω t
    let l' := stepLineInfR cur.2 (cur.1 0 + ω.getD (2 * t) 0)
    (l', stepPointInfR l' (cur.2 0 + ω.getD (2 * t + 1) 0))

def ZeroEdgeCircuit {R : Type*} [CommRing R] (k : ℕ) (ω : List R) : Prop :=
  4 ≤ ω.length ∧ Even ω.length ∧ (∀ x ∈ ω, x ≠ 0) ∧
  (∀ j < k, (walkPairInf ω (ω.length / 2)).1 j = 0 ∧ (walkPairInf ω (ω.length / 2)).2 j = 0)

def rho {R : Type*} [CommRing R] : ℕ → List R → R
  | 0, [] => 1
  | _ + 1, [] => 0
  | 0, [a] => a
  | _ + 1, [_] => 0
  | 0, a :: b :: ws => a * rho 0 (b :: ws)
  | r + 1, a :: b :: ws => a * rho (r + 1) (b :: ws) + rho r ws

noncomputable def Umat {R : Type*} [CommRing R] (a : R) :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then Polynomial.C a else Polynomial.X
    else
      if j.val = 0 then 1 else 0

noncomputable def continuantMat {R : Type*} [CommRing R] :
    List R → Matrix (Fin 2) (Fin 2) (Polynomial R)
  | [] => 1
  | a :: ws => Umat a * continuantMat ws

def scaleAlt {R : Type*} [CommRing R] (a b : R) : List R → List R
  | [] => []
  | [x] => [a * x]
  | x :: y :: rest => (a * x) :: (b * y) :: scaleAlt a b rest

def interleavePos {R : Type*} [CommRing R] : List R → List R
  | [] => []
  | [a] => [a, 1]
  | a :: b :: rest => a :: 1 :: b :: (-1) :: interleavePos rest

def interleaveLift {R : Type*} [CommRing R] : List R → List R
  | [] => []
  | [a] => [-a, 1]
  | a :: b :: rest => (-a) :: 1 :: b :: (-1) :: interleaveLift rest

structure R19_4_2_BFSLowerBounds : Prop where
  k27_ge_36 : GirthAtLeast (DGraph 27 (ZMod 3)) 36
  k33_ge_40 : GirthAtLeast (DGraph 33 (ZMod 3)) 40
  k36_ge_48 : GirthAtLeast (DGraph 36 (ZMod 3)) 48
  k40_ge_50 : GirthAtLeast (DGraph 40 (ZMod 3)) 50
  k43_ge_52 : GirthAtLeast (DGraph 43 (ZMod 3)) 52

/-! ### Definitional bridges to `LazebnikUstimenko` -/

private lemma DGraph_eq (k : ℕ) (F : Type*) [CommRing F] :
    DGraph k F = LazebnikUstimenko.DGraph k F := by
  ext u v
  cases u <;> cases v <;> rfl

private lemma DGraphOrig_eq (k : ℕ) (F : Type*) [CommRing F] :
    DGraphOrig k F = LazebnikUstimenko.DGraphOrig k F := by
  ext u v
  cases u <;> cases v <;> rfl

private lemma stepLineCoord_eq {k : ℕ} {F : Type*} [CommRing F] (p : Fin k → F) (x : F) :
    ∀ (j : ℕ) (hj : j < k), stepLineCoord p x j hj = LazebnikUstimenko.stepLineCoord p x j hj
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => by
    rw [stepLineCoord, LazebnikUstimenko.stepLineCoord, stepLineCoord_eq p x 1]
  | j + 3, _ => by
    rw [stepLineCoord, LazebnikUstimenko.stepLineCoord, stepLineCoord_eq p x (j + 1)]

private lemma stepPointCoord_eq {k : ℕ} {F : Type*} [CommRing F] (l : Fin k → F) (x : F) :
    ∀ (j : ℕ) (hj : j < k), stepPointCoord l x j hj = LazebnikUstimenko.stepPointCoord l x j hj
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | j + 3, _ => by
    rw [stepPointCoord, LazebnikUstimenko.stepPointCoord, stepPointCoord_eq l x (j + 1)]

private lemma stepLine_eq {k : ℕ} {F : Type*} [CommRing F] :
    (stepLine : (Fin k → F) → F → Fin k → F) = LazebnikUstimenko.stepLine := by
  funext p x j
  exact stepLineCoord_eq p x j.val j.isLt

private lemma stepPoint_eq {k : ℕ} {F : Type*} [CommRing F] :
    (stepPoint : (Fin k → F) → F → Fin k → F) = LazebnikUstimenko.stepPoint := by
  funext l x j
  exact stepPointCoord_eq l x j.val j.isLt

private lemma stepLineInfR_eq {R : Type*} [CommRing R] (p : ℕ → R) (x : R) :
    ∀ j : ℕ, stepLineInfR p x j = LazebnikUstimenko.stepLineInfR p x j
  | 0 => rfl
  | 1 => rfl
  | 2 => by rw [stepLineInfR, LazebnikUstimenko.stepLineInfR, stepLineInfR_eq p x 1]
  | j + 3 => by rw [stepLineInfR, LazebnikUstimenko.stepLineInfR, stepLineInfR_eq p x (j + 1)]

private lemma stepPointInfR_eq {R : Type*} [CommRing R] (l : ℕ → R) (x : R) :
    ∀ j : ℕ, stepPointInfR l x j = LazebnikUstimenko.stepPointInfR l x j
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | j + 3 => by rw [stepPointInfR, LazebnikUstimenko.stepPointInfR, stepPointInfR_eq l x (j + 1)]

private lemma walkPairInf_eq {R : Type*} [CommRing R] (ω : List R) :
    ∀ t : ℕ, walkPairInf ω t = LazebnikUstimenko.walkPairInf ω t
  | 0 => rfl
  | t + 1 => by
    rw [walkPairInf, LazebnikUstimenko.walkPairInf, walkPairInf_eq ω t]
    have hL : stepLineInfR (LazebnikUstimenko.walkPairInf ω t).2
        ((LazebnikUstimenko.walkPairInf ω t).1 0 + ω.getD (2 * t) 0) =
        LazebnikUstimenko.stepLineInfR (LazebnikUstimenko.walkPairInf ω t).2
          ((LazebnikUstimenko.walkPairInf ω t).1 0 + ω.getD (2 * t) 0) :=
      funext (stepLineInfR_eq _ _)
    rw [hL]
    congr 1
    exact funext (stepPointInfR_eq _ _)

private lemma ZeroEdgeCircuit_eq {R : Type*} [CommRing R] (k : ℕ) (ω : List R) :
    ZeroEdgeCircuit k ω = LazebnikUstimenko.ZeroEdgeCircuit k ω := by
  simp only [ZeroEdgeCircuit, LazebnikUstimenko.ZeroEdgeCircuit, walkPairInf_eq]

private lemma rho_eq {R : Type*} [CommRing R] :
    ∀ (r : ℕ) (w : List R), rho r w = LazebnikUstimenko.rho r w
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, [_] => rfl
  | _ + 1, [_] => rfl
  | 0, a :: b :: ws => by rw [rho, LazebnikUstimenko.rho, rho_eq 0 (b :: ws)]
  | r + 1, a :: b :: ws => by
    rw [rho, LazebnikUstimenko.rho, rho_eq (r + 1) (b :: ws), rho_eq r ws]

private lemma Umat_eq {R : Type*} [CommRing R] (a : R) :
    Umat a = LazebnikUstimenko.Umat a := by
  apply Matrix.ext
  intro i j
  match i, j with
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 1, 0 => rfl
  | 1, 1 => rfl

private lemma continuantMat_eq {R : Type*} [CommRing R] :
    ∀ w : List R, continuantMat w = LazebnikUstimenko.continuantMat w
  | [] => rfl
  | a :: ws => by rw [continuantMat, LazebnikUstimenko.continuantMat, Umat_eq, continuantMat_eq ws]

private lemma scaleAlt_eq {R : Type*} [CommRing R] (a b : R) :
    ∀ w : List R, scaleAlt a b w = LazebnikUstimenko.scaleAlt a b w
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by rw [scaleAlt, LazebnikUstimenko.scaleAlt, scaleAlt_eq a b rest]

private lemma interleavePos_eq {R : Type*} [CommRing R] :
    ∀ w : List R, interleavePos w = LazebnikUstimenko.interleavePos w
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by rw [interleavePos, LazebnikUstimenko.interleavePos, interleavePos_eq rest]

private lemma interleaveLift_eq {R : Type*} [CommRing R] :
    ∀ w : List R, interleaveLift w = LazebnikUstimenko.interleaveLift w
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by rw [interleaveLift, LazebnikUstimenko.interleaveLift, interleaveLift_eq rest]

/-! ### Original v2 Principal Theorems Matching `Challenge.lean` -/

theorem D9_D10_exact_girth_14_all_q_ge_4 (F : Type*) [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F) :
    HasExactGirth (DGraph 9 F) 14 ∧ HasExactGirth (DGraph 10 F) 14 := by
  rw [DGraph_eq, DGraph_eq]
  exact LazebnikUstimenko.D9_D10_exact_girth_14_all_q_ge_4 F hcard

theorem D9_D10_orig_exact_girth_14_all_q_ge_4 (F : Type*) [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F) :
    HasExactGirth (DGraphOrig 9 F) 14 ∧ HasExactGirth (DGraphOrig 10 F) 14 := by
  rw [DGraphOrig_eq, DGraphOrig_eq]
  exact LazebnikUstimenko.D9_D10_orig_exact_girth_14_all_q_ge_4 F hcard

theorem D9_D10_exact_girth_14_galoisField (p n : ℕ) [Fact p.Prime]
    (hn : n ≠ 0) (hq : 4 ≤ p ^ n) :
    HasExactGirth (DGraph 9 (GaloisField p n)) 14 ∧
    HasExactGirth (DGraph 10 (GaloisField p n)) 14 := by
  rw [DGraph_eq, DGraph_eq]
  exact LazebnikUstimenko.D9_D10_exact_girth_14_galoisField p n hn hq

theorem DS28_table7_blank_cells_27_32 :
    HasExactGirth (DGraph 9 (GaloisField 3 3)) 14 ∧
    HasExactGirth (DGraph 10 (GaloisField 3 3)) 14 ∧
    HasExactGirth (DGraph 9 (GaloisField 2 5)) 14 ∧
    HasExactGirth (DGraph 10 (GaloisField 2 5)) 14 := by
  rw [DGraph_eq, DGraph_eq, DGraph_eq, DGraph_eq]
  exact LazebnikUstimenko.DS28_table7_blank_cells_27_32

theorem card_admissible_ge_two_of_card_ge_four (F : Type*) [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F) :
    2 ≤ Nat.card {c : F // Admissible c} := by
  exact LazebnikUstimenko.card_admissible_ge_two_of_card_ge_four F hcard

theorem D2_exact_girth_law {s k : ℕ} (hs : 3 ≤ s) (hk2 : 2 ≤ k)
    (hlo : 2 ^ (s - 1) - 4 < k) (hhi : k ≤ 2 ^ s - 4) :
    HasExactGirth (DGraph k (ZMod 2)) (2 ^ s) := by
  rw [DGraph_eq]
  exact LazebnikUstimenko.D2_exact_girth_law hs hk2 hlo hhi

theorem D2_exact_girth_orig_law {s k : ℕ} (hs : 3 ≤ s) (hk2 : 2 ≤ k)
    (hlo : 2 ^ (s - 1) - 4 < k) (hhi : k ≤ 2 ^ s - 4) :
    HasExactGirth (DGraphOrig k (ZMod 2)) (2 ^ s) := by
  rw [DGraphOrig_eq]
  exact LazebnikUstimenko.D2_exact_girth_orig_law hs hk2 hlo hhi

theorem D2_girth_gt_16_of_ge_13 {k : ℕ} (hk : 13 ≤ k) :
    GirthAtLeast (DGraph k (ZMod 2)) 32 ∧ ¬ HasCycleOfLen (DGraph k (ZMod 2)) 16 := by
  rw [DGraph_eq]
  exact LazebnikUstimenko.D2_girth_gt_16_of_ge_13 hk

theorem D3_exact_girths_highlights :
    HasExactGirth (DGraph 15 (ZMod 3)) 20 ∧ HasExactGirth (DGraph 16 (ZMod 3)) 20 ∧
    HasExactGirth (DGraph 47 (ZMod 3)) 52 ∧ HasExactGirth (DGraph 48 (ZMod 3)) 52 ∧
    HasExactGirth (DGraph 55 (ZMod 3)) 60 ∧ HasExactGirth (DGraph 56 (ZMod 3)) 60 ∧
    HasExactGirth (DGraph 79 (ZMod 3)) 84 ∧ HasExactGirth (DGraph 80 (ZMod 3)) 84 ∧
    HasExactGirth (DGraph 99 (ZMod 3)) 104 ∧
    HasExactGirth (DGraph 103 (ZMod 3)) 108 ∧ HasExactGirth (DGraph 104 (ZMod 3)) 108 := by
  simp only [DGraph_eq]
  exact ⟨LazebnikUstimenko.D3_k15_k16_exact_20.1,
         LazebnikUstimenko.D3_k15_k16_exact_20.2,
         LazebnikUstimenko.D3_k47_k48_exact_52.1,
         LazebnikUstimenko.D3_k47_k48_exact_52.2,
         LazebnikUstimenko.D3_k55_k56_exact_60.1,
         LazebnikUstimenko.D3_k55_k56_exact_60.2,
         LazebnikUstimenko.D3_k79_k80_exact_84.1,
         LazebnikUstimenko.D3_k79_k80_exact_84.2,
         LazebnikUstimenko.D3_k99_exact_104,
         LazebnikUstimenko.D3_k103_k104_exact_108.1,
         LazebnikUstimenko.D3_k103_k104_exact_108.2⟩

theorem D3_k52_bounds_56_60 :
    GirthAtLeast (DGraph 52 (ZMod 3)) 56 ∧ GirthAtMost (DGraph 52 (ZMod 3)) 60 := by
  rw [DGraph_eq]
  exact LazebnikUstimenko.D3_k52_bounds_56_60

/-! ### Theorem 5(a) -/

theorem D_girthAtLeast_LU {m : ℕ} (hm : 2 ≤ m) (F : Type*) [CommRing F] [IsDomain F] :
    GirthAtLeast (DGraph m F) (if Odd m then m + 5 else m + 4) := by
  rw [DGraph_eq]
  exact LazebnikUstimenko.D_girthAtLeast_LU hm F

theorem D_odd_girth_lower_bound {k : ℕ} (hk : 1 ≤ k) (F : Type*) [CommRing F] [IsDomain F] :
    GirthAtLeast (DGraph (2 * k + 1) F) (2 * k + 6) ∧
    GirthAtLeast (DGraphOrig (2 * k + 1) F) (2 * k + 6) := by
  rw [DGraph_eq, DGraphOrig_eq]
  exact ⟨LazebnikUstimenko.D_odd_girthAtLeast hk F,
    (LazebnikUstimenko.D_odd_girthAtLeast hk F).of_iso
      (LazebnikUstimenko.DGraph_iso_DGraphOrig (2 * k + 1) F)⟩

theorem D_even_girth_lower_bound {k : ℕ} (hk : 1 ≤ k) (F : Type*) [CommRing F] [IsDomain F] :
    GirthAtLeast (DGraph (2 * k) F) (2 * k + 4) ∧
    GirthAtLeast (DGraphOrig (2 * k) F) (2 * k + 4) := by
  rw [DGraph_eq, DGraphOrig_eq]
  exact ⟨LazebnikUstimenko.D_even_girthAtLeast hk F,
    (LazebnikUstimenko.D_even_girthAtLeast hk F).of_iso
      (LazebnikUstimenko.DGraph_iso_DGraphOrig (2 * k) F)⟩

theorem plAdj_iff_plAdjOrig_signFlip {k : ℕ} {F : Type*} [CommRing F] (p l : Fin k → F) :
    PLAdj k F p l ↔ PLAdjOrig k F (signFlipVec p) (signFlipVec l) := by
  exact LazebnikUstimenko.plAdj_iff_plAdjOrig_signFlip p l

theorem DGraph_iso_DGraphOrig_nonempty (k : ℕ) (F : Type*) [CommRing F] :
    Nonempty (DGraph k F ≃g DGraphOrig k F) := by
  rw [DGraph_eq, DGraphOrig_eq]
  exact ⟨LazebnikUstimenko.DGraph_iso_DGraphOrig k F⟩

/-! ### Full Theorem 5(b) -/

theorem D9_D10_exact_girth_14_of_admissible (F : Type*) [Field F] {c : F}
    (hc : Admissible c) :
    HasExactGirth (DGraph 9 F) 14 ∧ HasExactGirth (DGraph 10 F) 14 ∧
    HasExactGirth (DGraphOrig 9 F) 14 ∧ HasExactGirth (DGraphOrig 10 F) 14 := by
  rw [DGraph_eq, DGraph_eq, DGraphOrig_eq, DGraphOrig_eq]
  have h9 := LazebnikUstimenko.D9_exact_girth_14_of_admissible (F := F) hc
  have h10 := LazebnikUstimenko.D10_exact_girth_14_of_admissible (F := F) hc
  exact ⟨h9, h10, h9.of_iso (LazebnikUstimenko.DGraph_iso_DGraphOrig 9 F),
    h10.of_iso (LazebnikUstimenko.DGraph_iso_DGraphOrig 10 F)⟩

theorem D9_D10_exact_girth_14_infinite (F : Type*) [Field F] [Infinite F] :
    HasExactGirth (DGraph 9 F) 14 ∧ HasExactGirth (DGraph 10 F) 14 ∧
    HasExactGirth (DGraphOrig 9 F) 14 ∧ HasExactGirth (DGraphOrig 10 F) 14 := by
  rw [DGraph_eq, DGraph_eq, DGraphOrig_eq, DGraphOrig_eq]
  rcases LazebnikUstimenko.D9_D10_exact_girth_14_infinite F with ⟨h9, h10⟩
  exact ⟨h9, h10, h9.of_iso (LazebnikUstimenko.DGraph_iso_DGraphOrig 9 F),
    h10.of_iso (LazebnikUstimenko.DGraph_iso_DGraphOrig 10 F)⟩

open scoped Classical in
theorem card_admissible_exact (F : Type*) [Field F] [Fintype F] :
    Nat.card {c : F // Admissible c} =
      if (2 : F) = 0 then Fintype.card F - 2
      else if IsSquare (2 : F) then Fintype.card F - 5
      else Fintype.card F - 3 := by
  exact LazebnikUstimenko.card_admissible_exact F

theorem no_admissible_zmod3 (c : ZMod 3) : ¬ Admissible c := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact LazebnikUstimenko.no_admissible_zmod3 c

theorem walk14_D11_fails_closure {F : Type*} [Field F] {c : F} (hc : Admissible c) :
    let a := (1 - c) / (1 + c)
    let b := (c - 1) / (c ^ 2 + 2 * c - 1)
    let d := 2 * c / (c ^ 2 + 2 * c - 1)
    let p0 : Fin 11 → F := 0
    let l1 := stepLine p0 0
    let p2 := stepPoint l1 1
    let l3 := stepLine p2 a
    let p4 := stepPoint l3 b
    let l5 := stepLine p4 c
    let p6 := stepPoint l5 d
    let l7 := stepLine p6 a
    let p8 := stepPoint l7 b
    let l9 := stepLine p8 c
    let p10 := stepPoint l9 0
    let l11 := stepLine p10 0
    let p12 := stepPoint l11 1
    let l13 := stepLine p12 1
    let p14 := stepPoint l13 0
    p14 ⟨10, Nat.lt_succ_self 10⟩ = c * (c - 1) / (c ^ 2 + 2 * c - 1) ∧ p14 ≠ 0 := by
  simp only [stepLine_eq, stepPoint_eq]
  exact LazebnikUstimenko.walk14_D11_fails_closure hc

theorem walk14_D11_orig_fails_closure {F : Type*} [Field F] {c : F} (hc : Admissible c) :
    let a := (1 - c) / (1 + c)
    let b := (c - 1) / (c ^ 2 + 2 * c - 1)
    let d := 2 * c / (c ^ 2 + 2 * c - 1)
    let p0 : Fin 11 → F := 0
    let p14 := stepPoint (stepLine (stepPoint (stepLine (stepPoint (stepLine
      (stepPoint (stepLine (stepPoint (stepLine (stepPoint (stepLine (stepPoint
      (stepLine p0 0) 1) a) b) c) d) a) b) c) 0) 0) 1) 1) 0
    signFlipVec p14 ⟨10, Nat.lt_succ_self 10⟩ = c * (c - 1) / (c ^ 2 + 2 * c - 1) ∧
    signFlipVec p14 ≠ 0 := by
  simp only [stepLine_eq, stepPoint_eq]
  exact LazebnikUstimenko.walk14_D11_orig_fails_closure hc

/-! ### Theorem 7 -/

theorem half_turn_law_and_rescale {R : Type*} [CommRing R] [IsDomain R] {s : ℕ} (hs : 1 ≤ s)
    {ω : List R} (hlen : ω.length = 4 * s + 6) (hnz : ∀ x ∈ ω, x ≠ 0) :
    (ZeroEdgeCircuit (4 * s + 1) ω ↔ ZeroEdgeCircuit (4 * s + 2) ω) ∧
    (ZeroEdgeCircuit (4 * s + 2) ω ↔
      ∃ A B : R, A ≠ 0 ∧ B ≠ 0 ∧
        (∀ j, j < 2 * s + 3 →
          if Even j then
            B * ω.getD (j + (2 * s + 3)) 0 = A * ω.getD j 0
          else
            A * ω.getD (j + (2 * s + 3)) 0 = B * ω.getD j 0) ∧
        Polynomial.C A * continuantMat (ω.take (2 * s + 3)) 0 0 +
          Polynomial.C B * continuantMat (ω.take (2 * s + 3)) 1 1 =
          Polynomial.C (A * (ω.take (2 * s + 3)).prod)) ∧
    (∀ A B : R, A ≠ 0 → B ≠ 0 →
      Polynomial.C A * continuantMat (ω.take (2 * s + 3)) 0 0 +
        Polynomial.C B * continuantMat (ω.take (2 * s + 3)) 1 1 =
        Polynomial.C (A * (ω.take (2 * s + 3)).prod) →
      ZeroEdgeCircuit (4 * s + 2)
        (scaleAlt A B (ω.take (2 * s + 3)) ++ scaleAlt A B (ω.take (2 * s + 3)))) := by
  simp only [ZeroEdgeCircuit_eq, continuantMat_eq, scaleAlt_eq]
  exact LazebnikUstimenko.half_turn_law_and_rescale hs hlen hnz

theorem thm7b_char2_families_dyadic {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) = 0) {c : R} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a + b) :
    (∀ t : ℕ, 1 ≤ t →
      HasExactGirth (DGraph (2 ^ t * (2 ^ a + 2 ^ b - 1) - 5) R) (2 ^ t * (2 ^ a + 2 ^ b - 1)) ∧
      HasExactGirth (DGraph (2 ^ t * (2 ^ a + 2 ^ b - 1) - 4) R) (2 ^ t * (2 ^ a + 2 ^ b - 1))) ∧
    (∀ t : ℕ, 1 ≤ t →
      HasExactGirth (DGraph (2 ^ t * ((2 ^ b - 1) * 2 ^ a + 1) - 5) R)
        (2 ^ t * ((2 ^ b - 1) * 2 ^ a + 1)) ∧
      HasExactGirth (DGraph (2 ^ t * ((2 ^ b - 1) * 2 ^ a + 1) - 4) R)
        (2 ^ t * ((2 ^ b - 1) * 2 ^ a + 1))) := by
  simp only [DGraph_eq]
  exact LazebnikUstimenko.thm7b_char2_families_dyadic h2 hc0 hc1 ha hb hab

theorem thm7b_char2_families_finite (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (hcard : 4 ≤ Fintype.card F) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a + b) :
    (∀ t : ℕ, 1 ≤ t →
      HasExactGirth (DGraph (2 ^ t * (2 ^ a + 2 ^ b - 1) - 5) F) (2 ^ t * (2 ^ a + 2 ^ b - 1)) ∧
      HasExactGirth (DGraph (2 ^ t * (2 ^ a + 2 ^ b - 1) - 4) F) (2 ^ t * (2 ^ a + 2 ^ b - 1))) ∧
    (∀ t : ℕ, 1 ≤ t →
      HasExactGirth (DGraph (2 ^ t * ((2 ^ b - 1) * 2 ^ a + 1) - 5) F)
        (2 ^ t * ((2 ^ b - 1) * 2 ^ a + 1)) ∧
      HasExactGirth (DGraph (2 ^ t * ((2 ^ b - 1) * 2 ^ a + 1) - 4) F)
        (2 ^ t * ((2 ^ b - 1) * 2 ^ a + 1))) := by
  simp only [DGraph_eq]
  exact LazebnikUstimenko.thm7b_char2_families_finite F hcard ha hb hab

/-! ### Proposition 10 -/

theorem prop_8w_lift {R : Type*} [CommRing R] [IsDomain R] {w : ℕ} (hw : 1 ≤ w)
    {g : List R} (hlen : g.length = 2 * w + 1) (hnz : ∀ x ∈ g, x ≠ 0)
    (htr : continuantMat g 0 0 + continuantMat g 1 1 = Polynomial.C g.prod) :
    rho w (g ++ g).dropLast = g.prod ∧
    rho w (g ++ g).tail = g.prod ∧
    g.prod ≠ 0 ∧
    ZeroEdgeCircuit (8 * w - 1) (interleaveLift (g ++ g)) ∧
    ZeroEdgeCircuit (8 * w) (interleaveLift (g ++ g)) ∧
    (∀ x ∈ interleaveLift (g ++ g), x = 1 ∨ x = -1 ∨ (∃ y ∈ g, x = y ∨ x = -y)) ∧
    HasExactGirth (DGraph (8 * w - 1) R) (8 * w + 4) ∧
    HasExactGirth (DGraph (8 * w) R) (8 * w + 4) := by
  rw [continuantMat_eq] at htr
  simp only [rho_eq, ZeroEdgeCircuit_eq, interleaveLift_eq, DGraph_eq]
  exact LazebnikUstimenko.prop_8w_lift hw hlen hnz htr

theorem prop10_positive_interleave_lift {R : Type*} [CommRing R] [Nontrivial R] :
    (∀ {s : ℕ}, 1 ≤ s → ∀ {ω : List R}, ZeroEdgeCircuit (2 * s) ω →
      ZeroEdgeCircuit (4 * s + 3) (interleavePos ω)) ∧
    ((2 : R) = 0 → ∀ {w : ℕ}, 1 ≤ w → ∀ {ω : List R}, ZeroEdgeCircuit (4 * w) ω →
      ZeroEdgeCircuit (8 * w + 4) (interleavePos ω)) := by
  refine ⟨fun {s} hs {ω} hc => ?_, fun h2 {w} hw {ω} hc => ?_⟩
  · rw [ZeroEdgeCircuit_eq, interleavePos_eq]
    rw [ZeroEdgeCircuit_eq] at hc
    exact LazebnikUstimenko.zeroEdgeCircuit_interleavePos_4s_plus_3 hs hc
  · rw [ZeroEdgeCircuit_eq, interleavePos_eq]
    rw [ZeroEdgeCircuit_eq] at hc
    exact LazebnikUstimenko.zeroEdgeCircuit_interleavePos_char2_8w_plus_4 h2 hw hc

theorem prop10_three_smooth_lifts (R : Type*) [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) :
    HasExactGirth (DGraph 31 R) 36 ∧ HasExactGirth (DGraph 32 R) 36 ∧
    HasExactGirth (DGraph 39 R) 44 ∧ HasExactGirth (DGraph 40 R) 44 ∧
    HasExactGirth (DGraph 47 R) 52 ∧ HasExactGirth (DGraph 48 R) 52 ∧
    HasExactGirth (DGraph 55 R) 60 ∧ HasExactGirth (DGraph 56 R) 60 ∧
    HasExactGirth (DGraph 67 R) 72 ∧ HasExactGirth (DGraph 83 R) 88 ∧
    HasExactGirth (DGraph 99 R) 104 ∧ HasExactGirth (DGraph 115 R) 120 := by
  simp only [DGraph_eq]
  exact LazebnikUstimenko.prop10_three_smooth_lifts R h2 h3

/-! ### Theorem 9 -/

theorem thm9a_all_q_ge_4 (F : Type*) [Field F] [Fintype F] (hcard : 4 ≤ Fintype.card F) :
    HasExactGirth (DGraph 11 F) 16 ∧ HasExactGirth (DGraph 12 F) 16 ∧
    HasExactGirth (DGraph 13 F) 18 ∧ HasExactGirth (DGraph 14 F) 18 ∧
    HasExactGirth (DGraph 19 F) 24 ∧ HasExactGirth (DGraph 20 F) 24 ∧
    HasExactGirth (DGraph 21 F) 26 ∧ HasExactGirth (DGraph 22 F) 26 ∧
    HasExactGirth (DGraph 25 F) 30 ∧ HasExactGirth (DGraph 26 F) 30 ∧
    HasExactGirth (DGraph 27 F) 32 ∧
    HasExactGirth (DGraph 31 F) 36 ∧ HasExactGirth (DGraph 32 F) 36 ∧
    HasExactGirth (DGraph 43 F) 48 ∧
    HasExactGirth (DGraph 47 F) 52 ∧ HasExactGirth (DGraph 48 F) 52 ∧
    HasExactGirth (DGraph 55 F) 60 ∧ HasExactGirth (DGraph 56 F) 60 ∧
    HasExactGirth (DGraph 67 F) 72 ∧
    HasExactGirth (DGraph 99 F) 104 ∧
    HasExactGirth (DGraph 115 F) 120 := by
  simp only [DGraph_eq]
  exact LazebnikUstimenko.thm9a_all_q_ge_4 F hcard

theorem thm9a_infinite (F : Type*) [Field F] [Infinite F] :
    HasExactGirth (DGraph 11 F) 16 ∧ HasExactGirth (DGraph 12 F) 16 ∧
    HasExactGirth (DGraph 13 F) 18 ∧ HasExactGirth (DGraph 14 F) 18 ∧
    HasExactGirth (DGraph 19 F) 24 ∧ HasExactGirth (DGraph 20 F) 24 ∧
    HasExactGirth (DGraph 21 F) 26 ∧ HasExactGirth (DGraph 22 F) 26 ∧
    HasExactGirth (DGraph 25 F) 30 ∧ HasExactGirth (DGraph 26 F) 30 ∧
    HasExactGirth (DGraph 27 F) 32 ∧
    HasExactGirth (DGraph 31 F) 36 ∧ HasExactGirth (DGraph 32 F) 36 ∧
    HasExactGirth (DGraph 43 F) 48 ∧
    HasExactGirth (DGraph 47 F) 52 ∧ HasExactGirth (DGraph 48 F) 52 ∧
    HasExactGirth (DGraph 55 F) 60 ∧ HasExactGirth (DGraph 56 F) 60 ∧
    HasExactGirth (DGraph 67 F) 72 ∧
    HasExactGirth (DGraph 99 F) 104 ∧
    HasExactGirth (DGraph 115 F) 120 := by
  simp only [DGraph_eq]
  exact LazebnikUstimenko.thm9a_infinite F

theorem thm9b_k17_k18_except_gcd_30 (F : Type*) [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F)
    (hnot : ¬ ((3 : F) = 0 ∧ ∃ m : ℕ, Fintype.card F = 3 ^ m ∧ Nat.Coprime m 30)) :
    HasExactGirth (DGraph 17 F) 22 ∧ HasExactGirth (DGraph 18 F) 22 := by
  simp only [DGraph_eq]
  exact LazebnikUstimenko.thm9b_k17_k18_except_gcd_30 F hcard hnot

theorem thm9c_D28_binary :
    ZeroEdgeCircuit 28 (List.replicate 32 (1 : ZMod 2)) ∧
    HasExactGirth (DGraph 28 (ZMod 2)) 32 := by
  rw [ZeroEdgeCircuit_eq, DGraph_eq]
  exact LazebnikUstimenko.thm9c_D28_binary

theorem thm9c_k28_no_mod3_unit_solution (b : List (ZMod 3)) (hlen : b.length = 16)
    (hnz : ∀ x ∈ b, x ≠ 0) :
    continuantMat b 0 0 - continuantMat b 1 1 ≠ Polynomial.C b.prod := by
  rw [continuantMat_eq]
  exact LazebnikUstimenko.thm9c_k28_no_mod3_unit_solution b hlen hnz

theorem thm9c_k28_ring_obstruction {R : Type*} [CommRing R] (φ : R →+* ZMod 3)
    (b : List R) (hlen : b.length = 16)
    (hsol : continuantMat b 0 0 - continuantMat b 1 1 = Polynomial.C b.prod) :
    φ b.prod = 0 := by
  rw [continuantMat_eq] at hsol
  exact LazebnikUstimenko.thm9c_k28_ring_obstruction φ b hlen hsol

theorem thm9c_k28_int_dvd_three (b : List ℤ) (hlen : b.length = 16)
    (hsol : continuantMat b 0 0 - continuantMat b 1 1 = Polynomial.C b.prod) :
    (3 : ℤ) ∣ b.prod := by
  rw [continuantMat_eq] at hsol
  exact LazebnikUstimenko.thm9c_k28_int_dvd_three b hlen hsol

theorem thm9c_variety_exponents :
    (∀ s : ℕ, (2 * (s : ℤ) + 2) - ∑ r ∈ Finset.Icc 1 s, (2 * (r : ℤ)) = ((s : ℤ) + 1) * (2 - s)) ∧
    (∀ s : ℕ, (2 * (s : ℤ) + 3) - ∑ j ∈ Finset.range (s + 1), (2 * (j : ℤ) + 1) = 2 - (s : ℤ) ^ 2) ∧
    ((7 : ℤ) + 1) * (2 - 7) = -40 := by
  exact LazebnikUstimenko.thm9c_variety_exponents

/-! ### Full Theorem 11(a) and Conditional Theorem 11(b) -/

theorem D3_exact_girths_remaining :
    HasExactGirth (DGraph 2 (ZMod 3)) 6 ∧ HasExactGirth (DGraph 3 (ZMod 3)) 8 ∧
    HasExactGirth (DGraph 7 (ZMod 3)) 12 ∧ HasExactGirth (DGraph 8 (ZMod 3)) 12 ∧
    HasExactGirth (DGraph 13 (ZMod 3)) 18 ∧ HasExactGirth (DGraph 14 (ZMod 3)) 18 ∧
    HasExactGirth (DGraph 19 (ZMod 3)) 24 ∧
    HasExactGirth (DGraph 23 (ZMod 3)) 28 ∧ HasExactGirth (DGraph 24 (ZMod 3)) 28 ∧
    HasExactGirth (DGraph 31 (ZMod 3)) 36 ∧ HasExactGirth (DGraph 32 (ZMod 3)) 36 ∧
    HasExactGirth (DGraph 35 (ZMod 3)) 40 ∧
    HasExactGirth (DGraph 49 (ZMod 3)) 54 ∧ HasExactGirth (DGraph 50 (ZMod 3)) 54 ∧
    HasExactGirth (DGraph 51 (ZMod 3)) 56 ∧ HasExactGirth (DGraph 67 (ZMod 3)) 72 := by
  simp only [DGraph_eq]
  exact ⟨LazebnikUstimenko.D3_k2_exact_6, LazebnikUstimenko.D3_k3_exact_8,
         LazebnikUstimenko.D3_k7_k8_exact_12.1, LazebnikUstimenko.D3_k7_k8_exact_12.2,
         LazebnikUstimenko.D3_k13_k14_exact_18.1, LazebnikUstimenko.D3_k13_k14_exact_18.2,
         LazebnikUstimenko.D3_k19_exact_24,
         LazebnikUstimenko.D3_k23_k24_exact_28.1, LazebnikUstimenko.D3_k23_k24_exact_28.2,
         LazebnikUstimenko.D3_k31_k32_exact_36.1, LazebnikUstimenko.D3_k31_k32_exact_36.2,
         LazebnikUstimenko.D3_k35_exact_40,
         LazebnikUstimenko.D3_k49_k50_exact_54.1, LazebnikUstimenko.D3_k49_k50_exact_54.2,
         LazebnikUstimenko.D3_k51_exact_56, LazebnikUstimenko.D3_k67_exact_72⟩

theorem D3_upper_bounds_30_34_39_42 :
    GirthAtMost (DGraph 30 (ZMod 3)) 36 ∧ GirthAtMost (DGraph 34 (ZMod 3)) 40 ∧
    GirthAtMost (DGraph 39 (ZMod 3)) 48 ∧ GirthAtMost (DGraph 42 (ZMod 3)) 50 := by
  simp only [DGraph_eq]
  exact ⟨LazebnikUstimenko.D3_k30_upper_36, LazebnikUstimenko.D3_k34_upper_40,
         LazebnikUstimenko.D3_k39_upper_48, LazebnikUstimenko.D3_k42_upper_50⟩

theorem R19_4_2_exact_table_from_bfs (hbfs : R19_4_2_BFSLowerBounds) :
    (∀ k, 27 ≤ k → k ≤ 30 → HasExactGirth (DGraph k (ZMod 3)) 36) ∧
    (∀ k, 33 ≤ k → k ≤ 34 → HasExactGirth (DGraph k (ZMod 3)) 40) ∧
    (∀ k, 36 ≤ k → k ≤ 39 → HasExactGirth (DGraph k (ZMod 3)) 48) ∧
    (∀ k, 40 ≤ k → k ≤ 42 → HasExactGirth (DGraph k (ZMod 3)) 50) ∧
    (∀ k, 43 ≤ k → k ≤ 48 → HasExactGirth (DGraph k (ZMod 3)) 52) := by
  have h27 : LazebnikUstimenko.GirthAtLeast (LazebnikUstimenko.DGraph 27 (ZMod 3)) 36 := by
    rw [← DGraph_eq]; exact hbfs.k27_ge_36
  have h33 : LazebnikUstimenko.GirthAtLeast (LazebnikUstimenko.DGraph 33 (ZMod 3)) 40 := by
    rw [← DGraph_eq]; exact hbfs.k33_ge_40
  have h36 : LazebnikUstimenko.GirthAtLeast (LazebnikUstimenko.DGraph 36 (ZMod 3)) 48 := by
    rw [← DGraph_eq]; exact hbfs.k36_ge_48
  have h40 : LazebnikUstimenko.GirthAtLeast (LazebnikUstimenko.DGraph 40 (ZMod 3)) 50 := by
    rw [← DGraph_eq]; exact hbfs.k40_ge_50
  have h43 : LazebnikUstimenko.GirthAtLeast (LazebnikUstimenko.DGraph 43 (ZMod 3)) 52 := by
    rw [← DGraph_eq]; exact hbfs.k43_ge_52
  simp only [DGraph_eq]
  exact LazebnikUstimenko.R19_4_2_exact_table_from_bfs ⟨h27, h33, h36, h40, h43⟩

end LazebnikUstimenkoChallenge
