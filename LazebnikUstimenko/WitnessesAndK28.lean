/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LazebnikUstimenko.Continuant
public import LazebnikUstimenko.Char2AndStructure
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Theorem 9 (`thm:conj46-up-to-27`): Conjecture 46 Across `k ≤ 27`, Lifts Through `k = 115`,
`k = 17, 18` Across All Non-Excluded Regimes, and the `k = 28` Modulo-3 Barrier

This module proves **Theorem 9** of the companion paper 100% unconditionally inside Lean 4's
kernel (`0 sorry`, `0 native_decide`, standard axioms only):

1. **Generic computable continuant evaluator `rhoOp`** and polynomial/extension-field bridges
   for `ℤ`, `𝔽₂[c]`, `𝔽₃[c]`, `𝔽₉`, `𝔽₂₇`, and `11`-th roots of unity (`1 + ζ + ... + ζ¹⁰ = 0`).
2. **Theorem 9(a) (8 new base dimensions `12, 13, 14, 20, 21, 22, 25, 26` + odd partners `11, 19`
   + 11 lifted dimensions `27, 31, 32, 43, 47, 48, 55, 56, 67, 99, 115`)**:
   proved unconditionally for **every** finite field `F` with `|F| ≥ 4` (and every infinite field!)
   using our pure-kernel continuant witnesses + pure-kernel interleaving lifts (`interleavePos` and
   `prop_8w_lift`), with zero external hypotheses. Also includes the Proposition 10 `p ≥ 5` lift
   corollary at `k ∈ {31, 32, 39, 40, 47, 48, 55, 56, 67, 83, 99, 115}`.
3. **Theorem 9(b) (`k = 17, 18`, girth 22)**:
   proved unconditionally for every finite field `F` with `|F| ≥ 4` except possibly `q = 3^m`
   with `gcd(m, 30) = 1` (covering `p ≥ 5`, `p = 2`, `q = 3^(2j)` via `𝔽₉`, `q = 3^(3j)` via
   `𝔽₂₇`, and `q = 3^(5j)` via our pure-kernel 11th-root-of-unity witness `[1, ζ, ..., ζ¹⁰]`).
4. **Theorem 9(c) (`k = 28` barrier)**:
   * `D(28, ZMod 2)` has exact girth `32` with explicit all-ones zero-edge circuit `(1)^32`;
   * Pure-kernel `8 + 8` exhaustion over `(𝔽₃ˣ)¹⁶` proving zero unit antiperiodic solutions mod 3;
   * Ring-homomorphism obstruction: for any commutative ring `R`, `φ : R →+* ZMod 3`, and
     antiperiodic `k = 28` half-type `b : List R`, `φ b.prod = 0` (in particular `3 ∣ b.prod` for
     every `b : List ℤ`);
   * Exact circuit-variety exponents `χ_{4s} = (s + 1)(2 - s)` (`χ_{28} = -40`) and
     `χ_{4s+2} = 2 - s²`.
-/

@[expose] public section

namespace LazebnikUstimenko

open Polynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### Part 1: Finite-Range Trace/Diff Criteria & Generic Computable `rhoOp` -/

lemma continuantMat_trace_iff_rho {R : Type*} [CommRing R] {s : ℕ}
    {g : List R} (hlen : g.length = 2 * s + 3) :
    continuantMat g 0 0 + continuantMat g 1 1 = C g.prod ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ s + 1 → rho r g + rho (r - 1) g.tail.dropLast = 0 := by
  have hg2 : 2 ≤ g.length := by omega
  constructor
  · intro h r hr1 hr2
    have hc := congrArg (fun p : Polynomial R => p.coeff r) h
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [coeff_add, continuantMat_00, continuantMat_11 hg2, contPoly_coeff, coeff_X_mul,
      coeff_C, if_neg (Nat.succ_ne_zero r')] at hc
    simpa using hc
  · intro h
    ext r
    cases r with
    | zero =>
      simp [continuantMat_00, continuantMat_11 hg2, contPoly_coeff, rho_zero]
    | succ r =>
      simp only [coeff_add, continuantMat_00, continuantMat_11 hg2, contPoly_coeff, coeff_X_mul,
        coeff_C, if_neg (Nat.succ_ne_zero r)]
      by_cases hle : r + 1 ≤ s + 1
      · exact h (r + 1) (by omega) hle
      · rw [rho_eq_zero_of_lt g (r + 1) (by omega),
          rho_eq_zero_of_lt g.tail.dropLast r (by simp [hlen]; omega), add_zero]

lemma continuantMat_diff_iff_rho {R : Type*} [CommRing R] {s : ℕ} (hs : 1 ≤ s)
    {b : List R} (hlen : b.length = 2 * s + 2) :
    continuantMat b 0 0 - continuantMat b 1 1 = C b.prod ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ s → rho r b - rho (r - 1) b.tail.dropLast = 0 := by
  have hb2 : 2 ≤ b.length := by omega
  constructor
  · intro h r hr1 hr2
    have hc := congrArg (fun p : Polynomial R => p.coeff r) h
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [coeff_sub, continuantMat_00, continuantMat_11 hb2, contPoly_coeff, coeff_X_mul,
      coeff_C, if_neg (Nat.succ_ne_zero r')] at hc
    simpa using hc
  · intro h
    ext r
    cases r with
    | zero =>
      simp [continuantMat_00, continuantMat_11 hb2, contPoly_coeff, rho_zero]
    | succ r =>
      simp only [coeff_sub, continuantMat_00, continuantMat_11 hb2, contPoly_coeff, coeff_X_mul,
        coeff_C, if_neg (Nat.succ_ne_zero r)]
      by_cases hle : r + 1 ≤ s
      · exact h (r + 1) (by omega) hle
      · by_cases heq : r + 1 = s + 1
        · have hr : r = s := by omega
          rw [heq, hr, rho_half_even b (s + 1) (by omega),
            rho_half_even b.tail.dropLast s (by simp [hlen]), sub_self]
        · rw [rho_eq_zero_of_lt b (r + 1) (by omega),
            rho_eq_zero_of_lt b.tail.dropLast r (by simp [hlen]; omega), sub_self]

lemma continuantMat_trace_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {s : ℕ}
    {g : List R} (hlen : g.length = 2 * s + 3)
    (h : continuantMat g 0 0 + continuantMat g 1 1 = C g.prod) :
    continuantMat (g.map f) 0 0 + continuantMat (g.map f) 1 1 = C (g.map f).prod := by
  rw [continuantMat_trace_iff_rho (s := s) (by simp [hlen])]
  rw [continuantMat_trace_iff_rho (s := s) hlen] at h
  intro r hr1 hr2
  have htdl : (g.map f).tail.dropLast = g.tail.dropLast.map f := by
    rw [← List.map_tail, ← List.map_dropLast]
  rw [htdl, rho_map, rho_map, ← map_add, h r hr1 hr2, map_zero]

lemma continuantMat_diff_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {s : ℕ}
    (hs : 1 ≤ s) {b : List R} (hlen : b.length = 2 * s + 2)
    (h : continuantMat b 0 0 - continuantMat b 1 1 = C b.prod) :
    continuantMat (b.map f) 0 0 - continuantMat (b.map f) 1 1 = C (b.map f).prod := by
  rw [continuantMat_diff_iff_rho (s := s) hs (by simp [hlen])]
  rw [continuantMat_diff_iff_rho (s := s) hs hlen] at h
  intro r hr1 hr2
  have htdl : (b.map f).tail.dropLast = b.tail.dropLast.map f := by
    rw [← List.map_tail, ← List.map_dropLast]
  rw [htdl, rho_map, rho_map, ← map_sub, h r hr1 hr2, map_zero]

/-- Generic computable `rho` evaluator on any carrier `α` with `(zero, one, add, mul)`. -/
def rhoOp {α : Type*} (zero one : α) (add mul : α → α → α) : ℕ → List α → α
  | 0, [] => one
  | _ + 1, [] => zero
  | 0, [a] => a
  | _ + 1, [a] => zero
  | 0, a :: b :: ws => mul a (rhoOp zero one add mul 0 (b :: ws))
  | r + 1, a :: b :: ws =>
    add (mul a (rhoOp zero one add mul (r + 1) (b :: ws))) (rhoOp zero one add mul r ws)

lemma eval_rhoOp {α R : Type*} [CommRing R] (zero one : α) (add mul : α → α → α) (ev : α → R)
    (h0 : ev zero = 0) (h1 : ev one = 1)
    (hadd : ∀ x y, ev (add x y) = ev x + ev y)
    (hmul : ∀ x y, ev (mul x y) = ev x * ev y) :
    ∀ (r : ℕ) (w : List α), ev (rhoOp zero one add mul r w) = rho r (w.map ev)
  | 0, [] => by simp [rhoOp, rho, h1]
  | _ + 1, [] => by simp [rhoOp, rho, h0]
  | 0, [a] => by simp [rhoOp, rho]
  | _ + 1, [a] => by simp [rhoOp, rho, h0]
  | 0, a :: b :: ws => by
    simp only [rhoOp, List.map_cons, rho, hmul]
    rw [← List.map_cons, eval_rhoOp zero one add mul ev h0 h1 hadd hmul 0 (b :: ws)]
  | r + 1, a :: b :: ws => by
    simp only [rhoOp, List.map_cons, rho, hadd, hmul]
    rw [← List.map_cons, eval_rhoOp zero one add mul ev h0 h1 hadd hmul (r + 1) (b :: ws),
      eval_rhoOp zero one add mul ev h0 h1 hadd hmul r ws]

/-! #### Computable univariate polynomials over `ZMod p` -/

abbrev PolyZMod (p : ℕ) := List (ZMod p)

def pzAdd {p : ℕ} : PolyZMod p → PolyZMod p → PolyZMod p
  | [], q => q
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: pzAdd as bs

def pzNeg {p : ℕ} (a : PolyZMod p) : PolyZMod p := a.map (-·)

def pzSub {p : ℕ} (a b : PolyZMod p) : PolyZMod p := pzAdd a (pzNeg b)

def pzMul {p : ℕ} : PolyZMod p → PolyZMod p → PolyZMod p
  | [], _ => []
  | a :: as, q => pzAdd (q.map (a * ·)) (0 :: pzMul as q)

def pzIsZero {p : ℕ} (a : PolyZMod p) : Bool := a.all (· == 0)

def pzEval {p : ℕ} {F : Type*} [CommRing F] (c : F) : PolyZMod p → F
  | [] => 0
  | a :: as => (a.val : F) + c * pzEval c as

lemma zmod_cast_add {p : ℕ} [NeZero p] {F : Type*} [CommRing F] [CharP F p] (a b : ZMod p) :
    (((a + b).val : ℕ) : F) = (a.val : F) + (b.val : F) := by
  have h := map_add (ZMod.castHom (dvd_refl p) F) a b
  simp only [ZMod.castHom_apply] at h
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.cast_eq_val] at h
  exact h

lemma zmod_cast_neg {p : ℕ} [NeZero p] {F : Type*} [CommRing F] [CharP F p] (a : ZMod p) :
    (((-a).val : ℕ) : F) = -(a.val : F) := by
  have h := map_neg (ZMod.castHom (dvd_refl p) F) a
  simp only [ZMod.castHom_apply] at h
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val] at h
  exact h

lemma zmod_cast_mul {p : ℕ} [NeZero p] {F : Type*} [CommRing F] [CharP F p] (a b : ZMod p) :
    (((a * b).val : ℕ) : F) = (a.val : F) * (b.val : F) := by
  have h := map_mul (ZMod.castHom (dvd_refl p) F) a b
  simp only [ZMod.castHom_apply] at h
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.cast_eq_val] at h
  exact h

lemma pzEval_add {p : ℕ} [NeZero p] {F : Type*} [CommRing F] [CharP F p] (c : F) :
    ∀ a b : PolyZMod p, pzEval c (pzAdd a b) = pzEval c a + pzEval c b
  | [], b => by simp [pzAdd, pzEval]
  | a :: as, [] => by simp [pzAdd, pzEval]
  | a :: as, b :: bs => by
    simp only [pzAdd, pzEval, zmod_cast_add, pzEval_add c as bs]; ring

lemma pzEval_neg {p : ℕ} [NeZero p] {F : Type*} [CommRing F] [CharP F p] (c : F) :
    ∀ a : PolyZMod p, pzEval c (pzNeg a) = -pzEval c a
  | [] => by simp [pzNeg, pzEval]
  | a :: as => by
    simp only [pzNeg, List.map_cons, pzEval, zmod_cast_neg]
    rw [show as.map (-·) = pzNeg as from rfl, pzEval_neg c as]; ring

lemma pzEval_sub {p : ℕ} [NeZero p] {F : Type*} [CommRing F] [CharP F p] (c : F)
    (a b : PolyZMod p) : pzEval c (pzSub a b) = pzEval c a - pzEval c b := by
  rw [pzSub, pzEval_add, pzEval_neg, sub_eq_add_neg]

lemma pzEval_map_mul {p : ℕ} [NeZero p] {F : Type*} [CommRing F] [CharP F p] (c : F) (a : ZMod p) :
    ∀ q : PolyZMod p, pzEval c (q.map (a * ·)) = (a.val : F) * pzEval c q
  | [] => by simp [pzEval]
  | b :: bs => by
    simp only [List.map_cons, pzEval, zmod_cast_mul, pzEval_map_mul c a bs]; ring

lemma pzEval_mul {p : ℕ} [NeZero p] {F : Type*} [CommRing F] [CharP F p] (c : F) :
    ∀ a b : PolyZMod p, pzEval c (pzMul a b) = pzEval c a * pzEval c b
  | [], _ => by simp [pzMul, pzEval]
  | a :: as, q => by
    simp only [pzMul, pzEval_add, pzEval_map_mul, pzEval, ZMod.val_zero, Nat.cast_zero, zero_add,
      pzEval_mul c as q]; ring

lemma pzEval_eq_zero_of_isZero {p : ℕ} [NeZero p] {F : Type*} [CommRing F] [CharP F p] (c : F) :
    ∀ a : PolyZMod p, pzIsZero a = true → pzEval c a = 0
  | [], _ => rfl
  | a :: as, h => by
    simp only [pzIsZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrest⟩
    simp only [pzEval, ZMod.val_zero, Nat.cast_zero, zero_add,
      pzEval_eq_zero_of_isZero c as hrest, mul_zero]

def checkPolyPer {p : ℕ} (s : ℕ) (g : List (PolyZMod p)) : Bool :=
  (List.range (s + 1)).all fun j =>
    pzIsZero (pzAdd (rhoOp [] [1] pzAdd pzMul (j + 1) g)
      (rhoOp [] [1] pzAdd pzMul j g.tail.dropLast))

def checkPolyAnti {p : ℕ} (s : ℕ) (b : List (PolyZMod p)) : Bool :=
  (List.range s).all fun j =>
    pzIsZero (pzSub (rhoOp [] [1] pzAdd pzMul (j + 1) b)
      (rhoOp [] [1] pzAdd pzMul j b.tail.dropLast))

lemma trace_of_checkPolyPer {p : ℕ} [Fact p.Prime] {F : Type*} [CommRing F] [CharP F p]
    {s : ℕ} {g : List (PolyZMod p)} (hlen : g.length = 2 * s + 3)
    (hchk : checkPolyPer s g = true) (c : F) :
    continuantMat (g.map (pzEval c)) 0 0 + continuantMat (g.map (pzEval c)) 1 1 =
      C (g.map (pzEval c)).prod := by
  have hp1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have h1 : pzEval c ([1] : PolyZMod p) = 1 := by simp [pzEval, hp1]
  rw [continuantMat_trace_iff_rho (s := s) (by simp [hlen])]
  intro r hr1 hr2
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  simp only [checkPolyPer, List.all_eq_true, List.mem_range] at hchk
  have hj := pzEval_eq_zero_of_isZero c _ (hchk j (by omega))
  rw [pzEval_add,
    eval_rhoOp [] [1] pzAdd pzMul (pzEval c) rfl h1 (pzEval_add c) (pzEval_mul c) (j + 1) g,
    eval_rhoOp [] [1] pzAdd pzMul (pzEval c) rfl h1 (pzEval_add c) (pzEval_mul c) j g.tail.dropLast] at hj
  have htdl : (g.map (pzEval c)).tail.dropLast = g.tail.dropLast.map (pzEval c) := by
    rw [← List.map_tail, ← List.map_dropLast]
  rw [htdl, Nat.add_sub_cancel]
  exact hj

lemma diff_of_checkPolyAnti {p : ℕ} [Fact p.Prime] {F : Type*} [CommRing F] [CharP F p]
    {s : ℕ} (hs : 1 ≤ s) {b : List (PolyZMod p)} (hlen : b.length = 2 * s + 2)
    (hchk : checkPolyAnti s b = true) (c : F) :
    continuantMat (b.map (pzEval c)) 0 0 - continuantMat (b.map (pzEval c)) 1 1 =
      C (b.map (pzEval c)).prod := by
  have hp1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have h1 : pzEval c ([1] : PolyZMod p) = 1 := by simp [pzEval, hp1]
  rw [continuantMat_diff_iff_rho (s := s) hs (by simp [hlen])]
  intro r hr1 hr2
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  simp only [checkPolyAnti, List.all_eq_true, List.mem_range] at hchk
  have hj := pzEval_eq_zero_of_isZero c _ (hchk j (by omega))
  rw [pzEval_sub,
    eval_rhoOp [] [1] pzAdd pzMul (pzEval c) rfl h1 (pzEval_add c) (pzEval_mul c) (j + 1) b,
    eval_rhoOp [] [1] pzAdd pzMul (pzEval c) rfl h1 (pzEval_add c) (pzEval_mul c) j b.tail.dropLast] at hj
  have htdl : (b.map (pzEval c)).tail.dropLast = b.tail.dropLast.map (pzEval c) := by
    rw [← List.map_tail, ← List.map_dropLast]
  rw [htdl, Nat.add_sub_cancel]
  exact hj

/-! ### Part 2: Explicit Table 1 Witnesses over `ℤ`, `𝔽₂[c]`, and `𝔽₃[c]` -/

def witZ_k12 : List ℤ := [1, -3, -2, -1, 3, 1, -1, -3]
def witZ_k14 : List ℤ := [1, -3, -1, -1, 1, 3, 2, -1, -1]
def witZ_k18 : List ℤ := [1, -3, -1, 3, -1, -3, 1, 2, -3, 1, 3]
def witZ_k20 : List ℤ := [-4, 1, 1, -3, 2, -1, -2, 3, 2, 1, -1, -3]
def witZ_k22 : List ℤ := [1, 1, -2, 2, -2, -3, -1, 4, -1, -1, 2, 2, -2]
def witZ_k26 : List ℤ := [1, 2, -3, -2, -3, -2, 1, 6, -1, -6, -1, 2, 3, 6, -3]

def checkIntPer (s : ℕ) (g : List ℤ) : Bool :=
  (List.range (s + 1)).all fun j =>
    rho (j + 1) g + rho j g.tail.dropLast == 0

def checkIntAnti (s : ℕ) (b : List ℤ) : Bool :=
  (List.range s).all fun j =>
    rho (j + 1) b - rho j b.tail.dropLast == 0

lemma trace_of_checkIntPer {s : ℕ} {g : List ℤ} (hlen : g.length = 2 * s + 3)
    (hchk : checkIntPer s g = true) :
    continuantMat g 0 0 + continuantMat g 1 1 = C g.prod := by
  rw [continuantMat_trace_iff_rho hlen]
  intro r hr1 hr2
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  simp only [checkIntPer, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  simpa using hchk j (by omega)

lemma diff_of_checkIntAnti {s : ℕ} (hs : 1 ≤ s) {b : List ℤ} (hlen : b.length = 2 * s + 2)
    (hchk : checkIntAnti s b = true) :
    continuantMat b 0 0 - continuantMat b 1 1 = C b.prod := by
  rw [continuantMat_diff_iff_rho hs hlen]
  intro r hr1 hr2
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  simp only [checkIntAnti, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  simpa using hchk j (by omega)

lemma witZ_k12_diff : continuantMat witZ_k12 0 0 - continuantMat witZ_k12 1 1 = C witZ_k12.prod :=
  diff_of_checkIntAnti (s := 3) (by omega) rfl (by decide)

lemma witZ_k14_trace : continuantMat witZ_k14 0 0 + continuantMat witZ_k14 1 1 = C witZ_k14.prod :=
  trace_of_checkIntPer (s := 3) rfl (by decide)

lemma witZ_k18_trace : continuantMat witZ_k18 0 0 + continuantMat witZ_k18 1 1 = C witZ_k18.prod :=
  trace_of_checkIntPer (s := 4) rfl (by decide)

lemma witZ_k20_diff : continuantMat witZ_k20 0 0 - continuantMat witZ_k20 1 1 = C witZ_k20.prod :=
  diff_of_checkIntAnti (s := 5) (by omega) rfl (by decide)

lemma witZ_k22_trace : continuantMat witZ_k22 0 0 + continuantMat witZ_k22 1 1 = C witZ_k22.prod :=
  trace_of_checkIntPer (s := 5) rfl (by decide)

lemma witZ_k26_trace : continuantMat witZ_k26 0 0 + continuantMat witZ_k26 1 1 = C witZ_k26.prod :=
  trace_of_checkIntPer (s := 6) rfl (by decide)

-- Characteristic-2 polynomial witnesses over `𝔽₂[c]`
def pz2_1 : PolyZMod 2 := [1]
def pz2_c : PolyZMod 2 := [0, 1]
def pz2_cp1 : PolyZMod 2 := [1, 1]

def witF2_k12 : List (PolyZMod 2) := List.replicate 8 pz2_1
def witF2_k14 : List (PolyZMod 2) := List.replicate 7 pz2_1 ++ [pz2_c, pz2_cp1]
def witF2_k18 : List (PolyZMod 2) := List.replicate 7 pz2_1 ++ [pz2_c, pz2_c, pz2_c, pz2_cp1]
def witF2_k20 : List (PolyZMod 2) :=
  List.replicate 7 pz2_1 ++ [pz2_c, pz2_1, pz2_1, pz2_1, pz2_cp1]
def witF2_k22 : List (PolyZMod 2) :=
  [pz2_1, pz2_1, pz2_1, pz2_c, pz2_1, pz2_1, pz2_1, pz2_c, pz2_1, pz2_1, pz2_1, pz2_c, pz2_cp1]
def witF2_k26 : List (PolyZMod 2) :=
  pz2_c :: (List.replicate 7 pz2_1 ++ List.replicate 7 pz2_cp1)

lemma witF2_k12_chk : checkPolyAnti 3 witF2_k12 = true := by decide
lemma witF2_k14_chk : checkPolyPer 3 witF2_k14 = true := by decide
lemma witF2_k18_chk : checkPolyPer 4 witF2_k18 = true := by decide
lemma witF2_k20_chk : checkPolyAnti 5 witF2_k20 = true := by decide
lemma witF2_k22_chk : checkPolyPer 5 witF2_k22 = true := by decide
lemma witF2_k26_chk : checkPolyPer 6 witF2_k26 = true := by decide

-- Characteristic-3 polynomial witnesses over `𝔽₃[c]`
def pz3_1 : PolyZMod 3 := [1]
def pz3_m1 : PolyZMod 3 := [2]
def pz3_c : PolyZMod 3 := [0, 1]
def pz3_mc : PolyZMod 3 := [0, 2]
def pz3_cp1 : PolyZMod 3 := [1, 1]
def pz3_cm1 : PolyZMod 3 := [2, 1]
def pz3_1mc : PolyZMod 3 := [1, 2]
def pz3_m1mc : PolyZMod 3 := [2, 2]

def witF3_k12 : List (PolyZMod 3) :=
  [pz3_cm1, pz3_cp1, pz3_1, pz3_cp1, pz3_m1, pz3_cp1, pz3_c, pz3_m1]
def witF3_k14 : List (PolyZMod 3) := List.replicate 9 pz3_1
def witF3_k20 : List (PolyZMod 3) :=
  [pz3_1mc, pz3_1, pz3_cp1, pz3_c, pz3_cm1, pz3_m1, pz3_m1mc, pz3_mc,
   pz3_1mc, pz3_1, pz3_cp1, pz3_c]
def witF3_k22 : List (PolyZMod 3) :=
  [pz3_1, pz3_c, pz3_m1, pz3_cp1, pz3_1, pz3_cm1, pz3_m1,
   pz3_mc, pz3_m1, pz3_c, pz3_cm1, pz3_1, pz3_1mc]
def witF3_k26 : List (PolyZMod 3) :=
  [pz3_1, pz3_cm1, pz3_cp1, pz3_m1, pz3_c,
   pz3_1, pz3_cm1, pz3_cp1, pz3_m1, pz3_c,
   pz3_1, pz3_cm1, pz3_cp1, pz3_m1, pz3_c]

lemma witF3_k12_chk : checkPolyAnti 3 witF3_k12 = true := by decide
lemma witF3_k14_chk : checkPolyPer 3 witF3_k14 = true := by decide
lemma witF3_k20_chk : checkPolyAnti 5 witF3_k20 = true := by decide
lemma witF3_k22_chk : checkPolyPer 5 witF3_k22 = true := by decide
lemma witF3_k26_chk : checkPolyPer 6 witF3_k26 = true := by decide

/-- Helper: every entry of a `3`-smooth integer witness (entries in `{±1, ±2, ±3, ±4, ±6}`) is
nonzero in any integral domain `R` with `(2 : R) ≠ 0` and `(3 : R) ≠ 0`. -/
lemma int_cast_ne_zero_of_three_smooth {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) {z : ℤ}
    (hz : z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ)) : (z : R) ≠ 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using one_ne_zero
  · simpa using neg_ne_zero.2 one_ne_zero
  · simpa using h2
  · simpa using neg_ne_zero.2 h2
  · simpa using h3
  · simpa using neg_ne_zero.2 h3
  · have : (4 : R) = 2 * 2 := by norm_num
    simpa [this] using mul_ne_zero h2 h2
  · have : (-4 : R) = -(2 * 2) := by norm_num
    simpa [this] using neg_ne_zero.2 (mul_ne_zero h2 h2)
  · have : (6 : R) = 2 * 3 := by norm_num
    simpa [this] using mul_ne_zero h2 h3
  · have : (-6 : R) = -(2 * 3) := by norm_num
    simpa [this] using neg_ne_zero.2 (mul_ne_zero h2 h3)

/-- Helper: every entry of an `𝔽₂[c]` witness (in `{1, c, c + 1}`) evaluates to a nonzero element
whenever `c ∉ {0, 1}` in characteristic 2. -/
lemma pz2_eval_ne_zero {F : Type*} [CommRing F] [CharP F 2] [Nontrivial F]
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) {p : PolyZMod 2}
    (hp : p ∈ ([pz2_1, pz2_c, pz2_cp1] : List (PolyZMod 2))) : pzEval c p ≠ 0 := by
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simp [pz2_1, pzEval]
  · simp [pz2_c, pzEval, hc0]
  · simp only [pz2_cp1, pzEval, ZMod.val_one, Nat.cast_one, mul_zero, add_zero, mul_one]
    intro h; apply hc1; linear_combination h - h2

/-- Helper: every entry of an `𝔽₃[c]` witness (in `{±1, ±c, ±(c - 1), ±(c + 1)}`) evaluates to a
nonzero element whenever `c ∉ {0, 1, -1}` in characteristic 3. -/
lemma pz3_eval_ne_zero {F : Type*} [CommRing F] [CharP F 3] [Nontrivial F]
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hcm1 : c + 1 ≠ 0) {p : PolyZMod 3}
    (hp : p ∈ ([pz3_1, pz3_m1, pz3_c, pz3_mc, pz3_cp1, pz3_cm1, pz3_1mc, pz3_m1mc] : List (PolyZMod 3))) :
    pzEval c p ≠ 0 := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have hm1 : (2 : F) = -1 := by linear_combination h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [pz3_1, pzEval]
  · simp only [pz3_m1, pzEval, show (2 : ZMod 3).val = 2 by decide, Nat.cast_ofNat, mul_zero,
      add_zero, hm1]
    exact neg_ne_zero.2 one_ne_zero
  · simp [pz3_c, pzEval, hc0]
  · simp only [pz3_mc, pzEval, ZMod.val_zero, show (2 : ZMod 3).val = 2 by decide, Nat.cast_zero,
      Nat.cast_ofNat, mul_zero, add_zero, zero_add, hm1]
    intro h; exact hc0 (by linear_combination -h)
  · simp only [pz3_cp1, pzEval, ZMod.val_one, Nat.cast_one, mul_zero, add_zero, mul_one]
    intro h; exact hcm1 (by linear_combination h)
  · simp only [pz3_cm1, pzEval, ZMod.val_one, show (2 : ZMod 3).val = 2 by decide, Nat.cast_one,
      Nat.cast_ofNat, mul_zero, add_zero, mul_one, hm1]
    intro h; exact hc1 (by linear_combination h)
  · simp only [pz3_1mc, pzEval, ZMod.val_one, show (2 : ZMod 3).val = 2 by decide, Nat.cast_one,
      Nat.cast_ofNat, mul_zero, add_zero, hm1]
    intro h; exact hc1 (by linear_combination -h)
  · simp only [pz3_m1mc, pzEval, show (2 : ZMod 3).val = 2 by decide, Nat.cast_ofNat, mul_zero,
      add_zero, hm1]
    intro h; exact hcm1 (by linear_combination -h)

/-- Characteristic-case existence of base zero-edge circuits for ALL 5 pairs `(11,12), (13,14),
(19,20), (21,22), (25,26)` over ANY field `F` satisfying either `|F| ≥ 4` (finite) or `Infinite F`. -/
lemma exists_base_circuits_of_char_cases {F : Type*} [Field F]
    (hchar2 : (2 : F) = 0 → ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    (hchar3 : (3 : F) = 0 → ∃ c : F, c ≠ 0 ∧ c ≠ 1 ∧ c + 1 ≠ 0) :
    (∃ ω12 : List F, ω12.length = 16 ∧ ZeroEdgeCircuit 12 ω12) ∧
    (∃ g14 : List F, g14.length = 9 ∧ (∀ x ∈ g14, x ≠ 0) ∧
      continuantMat g14 0 0 + continuantMat g14 1 1 = C g14.prod) ∧
    (∃ ω20 : List F, ω20.length = 24 ∧ ZeroEdgeCircuit 20 ω20) ∧
    (∃ g22 : List F, g22.length = 13 ∧ (∀ x ∈ g22, x ≠ 0) ∧
      continuantMat g22 0 0 + continuantMat g22 1 1 = C g22.prod) ∧
    (∃ g26 : List F, g26.length = 15 ∧ (∀ x ∈ g26, x ≠ 0) ∧
      continuantMat g26 0 0 + continuantMat g26 1 1 = C g26.prod) := by
  by_cases h2 : (2 : F) = 0
  · -- Characteristic 2
    haveI : CharP F 2 := by
      rw [CharP.charP_iff_prime_eq_zero Nat.prime_two]; simpa using h2
    rcases hchar2 h2 with ⟨c, hc0, hc1⟩
    have hmem12 : ∀ p ∈ witF2_k12, p ∈ ([pz2_1, pz2_c, pz2_cp1] : List (PolyZMod 2)) := by decide
    have hmem14 : ∀ p ∈ witF2_k14, p ∈ ([pz2_1, pz2_c, pz2_cp1] : List (PolyZMod 2)) := by decide
    have hmem20 : ∀ p ∈ witF2_k20, p ∈ ([pz2_1, pz2_c, pz2_cp1] : List (PolyZMod 2)) := by decide
    have hmem22 : ∀ p ∈ witF2_k22, p ∈ ([pz2_1, pz2_c, pz2_cp1] : List (PolyZMod 2)) := by decide
    have hmem26 : ∀ p ∈ witF2_k26, p ∈ ([pz2_1, pz2_c, pz2_cp1] : List (PolyZMod 2)) := by decide
    have hnz : ∀ (w : List (PolyZMod 2)),
        (∀ p ∈ w, p ∈ ([pz2_1, pz2_c, pz2_cp1] : List (PolyZMod 2))) →
        ∀ x ∈ w.map (pzEval c), x ≠ 0 := by
      intro w hw x hx
      rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
      exact pz2_eval_ne_zero hc0 hc1 (hw p hp)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · let b := witF2_k12.map (pzEval c)
      refine ⟨b ++ b.map (-·), by simp [b, witF2_k12],
        zeroEdgeCircuit_antiperiodic (s := 3) (by omega) (by simp [b, witF2_k12])
          (hnz witF2_k12 hmem12) (diff_of_checkPolyAnti (by omega) rfl witF2_k12_chk c)⟩
    · exact ⟨witF2_k14.map (pzEval c), by simp [witF2_k14], hnz witF2_k14 hmem14,
        trace_of_checkPolyPer rfl witF2_k14_chk c⟩
    · let b := witF2_k20.map (pzEval c)
      refine ⟨b ++ b.map (-·), by simp [b, witF2_k20],
        zeroEdgeCircuit_antiperiodic (s := 5) (by omega) (by simp [b, witF2_k20])
          (hnz witF2_k20 hmem20) (diff_of_checkPolyAnti (by omega) rfl witF2_k20_chk c)⟩
    · exact ⟨witF2_k22.map (pzEval c), by simp [witF2_k22], hnz witF2_k22 hmem22,
        trace_of_checkPolyPer rfl witF2_k22_chk c⟩
    · exact ⟨witF2_k26.map (pzEval c), by simp [witF2_k26], hnz witF2_k26 hmem26,
        trace_of_checkPolyPer rfl witF2_k26_chk c⟩
  · by_cases h3 : (3 : F) = 0
    · -- Characteristic 3
      haveI : CharP F 3 := by
        rw [CharP.charP_iff_prime_eq_zero Nat.prime_three]; simpa using h3
      rcases hchar3 h3 with ⟨c, hc0, hc1, hcm1⟩
      have hmem12 : ∀ p ∈ witF3_k12,
          p ∈ ([pz3_1, pz3_m1, pz3_c, pz3_mc, pz3_cp1, pz3_cm1, pz3_1mc, pz3_m1mc] : List (PolyZMod 3)) := by decide
      have hmem14 : ∀ p ∈ witF3_k14,
          p ∈ ([pz3_1, pz3_m1, pz3_c, pz3_mc, pz3_cp1, pz3_cm1, pz3_1mc, pz3_m1mc] : List (PolyZMod 3)) := by decide
      have hmem20 : ∀ p ∈ witF3_k20,
          p ∈ ([pz3_1, pz3_m1, pz3_c, pz3_mc, pz3_cp1, pz3_cm1, pz3_1mc, pz3_m1mc] : List (PolyZMod 3)) := by decide
      have hmem22 : ∀ p ∈ witF3_k22,
          p ∈ ([pz3_1, pz3_m1, pz3_c, pz3_mc, pz3_cp1, pz3_cm1, pz3_1mc, pz3_m1mc] : List (PolyZMod 3)) := by decide
      have hmem26 : ∀ p ∈ witF3_k26,
          p ∈ ([pz3_1, pz3_m1, pz3_c, pz3_mc, pz3_cp1, pz3_cm1, pz3_1mc, pz3_m1mc] : List (PolyZMod 3)) := by decide
      have hnz : ∀ (w : List (PolyZMod 3)),
          (∀ p ∈ w, p ∈ ([pz3_1, pz3_m1, pz3_c, pz3_mc, pz3_cp1, pz3_cm1, pz3_1mc, pz3_m1mc] : List (PolyZMod 3))) →
          ∀ x ∈ w.map (pzEval c), x ≠ 0 := by
        intro w hw x hx
        rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
        exact pz3_eval_ne_zero hc0 hc1 hcm1 (hw p hp)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · let b := witF3_k12.map (pzEval c)
        refine ⟨b ++ b.map (-·), by simp [b, witF3_k12],
          zeroEdgeCircuit_antiperiodic (s := 3) (by omega) (by simp [b, witF3_k12])
            (hnz witF3_k12 hmem12) (diff_of_checkPolyAnti (by omega) rfl witF3_k12_chk c)⟩
      · exact ⟨witF3_k14.map (pzEval c), by simp [witF3_k14], hnz witF3_k14 hmem14,
          trace_of_checkPolyPer rfl witF3_k14_chk c⟩
      · let b := witF3_k20.map (pzEval c)
        refine ⟨b ++ b.map (-·), by simp [b, witF3_k20],
          zeroEdgeCircuit_antiperiodic (s := 5) (by omega) (by simp [b, witF3_k20])
            (hnz witF3_k20 hmem20) (diff_of_checkPolyAnti (by omega) rfl witF3_k20_chk c)⟩
      · exact ⟨witF3_k22.map (pzEval c), by simp [witF3_k22], hnz witF3_k22 hmem22,
          trace_of_checkPolyPer rfl witF3_k22_chk c⟩
      · exact ⟨witF3_k26.map (pzEval c), by simp [witF3_k26], hnz witF3_k26 hmem26,
          trace_of_checkPolyPer rfl witF3_k26_chk c⟩
    · -- Characteristic `0` or `p ≥ 5` (`2 ≠ 0 ∧ 3 ≠ 0`): cast the `3`-smooth integer witnesses!
      let f : ℤ →+* F := Int.castRingHom F
      have hsm12 : ∀ z ∈ witZ_k12, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ) := by decide
      have hsm14 : ∀ z ∈ witZ_k14, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ) := by decide
      have hsm20 : ∀ z ∈ witZ_k20, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ) := by decide
      have hsm22 : ∀ z ∈ witZ_k22, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ) := by decide
      have hsm26 : ∀ z ∈ witZ_k26, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ) := by decide
      have hnz : ∀ (w : List ℤ),
          (∀ z ∈ w, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ)) →
          ∀ x ∈ w.map f, x ≠ 0 := by
        intro w hw x hx
        rcases List.mem_map.1 hx with ⟨z, hz, rfl⟩
        exact int_cast_ne_zero_of_three_smooth h2 h3 (hw z hz)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · let b := witZ_k12.map f
        refine ⟨b ++ b.map (-·), by simp [b, witZ_k12],
          zeroEdgeCircuit_antiperiodic (s := 3) (by omega) (by simp [b, witZ_k12])
            (hnz witZ_k12 hsm12) (continuantMat_diff_map f (s := 3) (by omega) rfl witZ_k12_diff)⟩
      · exact ⟨witZ_k14.map f, by simp [witZ_k14], hnz witZ_k14 hsm14,
          continuantMat_trace_map f (s := 3) rfl witZ_k14_trace⟩
      · let b := witZ_k20.map f
        refine ⟨b ++ b.map (-·), by simp [b, witZ_k20],
          zeroEdgeCircuit_antiperiodic (s := 5) (by omega) (by simp [b, witZ_k20])
            (hnz witZ_k20 hsm20) (continuantMat_diff_map f (s := 5) (by omega) rfl witZ_k20_diff)⟩
      · exact ⟨witZ_k22.map f, by simp [witZ_k22], hnz witZ_k22 hsm22,
          continuantMat_trace_map f (s := 5) rfl witZ_k22_trace⟩
      · exact ⟨witZ_k26.map f, by simp [witZ_k26], hnz witZ_k26 hsm26,
          continuantMat_trace_map f (s := 6) rfl witZ_k26_trace⟩

/-- Helper converting a `ZeroEdgeCircuit (2 * t) ω` of length `2 * t + 4` (`t ≥ 1`) into
exact girths at `2 * t - 1` (if `t` even), `2 * t`, and the lifted odd dimension `4 * t + 3`. -/
lemma exact_girth_pair_and_lift_even {R : Type*} [CommRing R] [IsDomain R] {t : ℕ} (ht : 2 ≤ t)
    {ω : List R} (hlen : ω.length = 2 * t + 4) (hc : ZeroEdgeCircuit (2 * t) ω) :
    HasExactGirth (DGraph (2 * t - 1) R) (2 * t + 4) ∧
    HasExactGirth (DGraph (2 * t) R) (2 * t + 4) ∧
    HasExactGirth (DGraph (4 * t + 3) R) (4 * t + 8) := by
  have hw2t : ClosedNBWalk (DGraph (2 * t) R) (2 * t + 4) := by
    rw [← hlen]; exact closedNBWalk_of_zeroEdgeCircuit (by omega) hc
  have hge2t : GirthAtLeast (DGraph (2 * t) R) (2 * t + 4) :=
    D_even_girthAtLeast (k := t) (by omega) R
  have hex2t := hasExactGirth_of_closed_nb_walk_of_girthAtLeast hge2t hw2t
  have hge2tm1 : GirthAtLeast (DGraph (2 * t - 1) R) (2 * t + 4) := by
    have h := D_odd_girthAtLeast (k := t - 1) (by omega) R
    rw [show 2 * (t - 1) + 1 = 2 * t - 1 by omega, show 2 * (t - 1) + 6 = 2 * t + 4 by omega] at h
    exact h
  have hex2tm1 := hasExactGirth_of_le_ge hge2tm1 (girthAtMost_of_le (by omega) (by omega) hex2t.girthAtMost)
  have hlift := zeroEdgeCircuit_interleavePos_4s_plus_3 (s := t) (by omega) hc
  have hlen_l : (interleavePos ω).length = 4 * t + 8 := by rw [interleavePos_length, hlen]; omega
  have hwl : ClosedNBWalk (DGraph (4 * t + 3) R) (4 * t + 8) := by
    rw [← hlen_l]; exact closedNBWalk_of_zeroEdgeCircuit (by omega) hlift
  have hgel : GirthAtLeast (DGraph (4 * t + 3) R) (4 * t + 8) := by
    have h := D_odd_girthAtLeast (k := 2 * t + 1) (by omega) R
    rw [show 2 * (2 * t + 1) + 1 = 4 * t + 3 by omega, show 2 * (2 * t + 1) + 6 = 4 * t + 8 by omega] at h
    exact h
  exact ⟨hex2tm1, hex2t, hasExactGirth_of_closed_nb_walk_of_girthAtLeast hgel hwl⟩

/-- Helper converting a periodic continuant witness `g` of length `2 * w + 1` (`w ≥ 2`) into
exact girths at `4w - 3, 4w - 2`, Proposition 10 lifts `8w - 1, 8w`, and double-interleaving
lift `16w + 3` (`4 * (4w) + 3`)! -/
lemma exact_girth_periodic_and_two_lifts {R : Type*} [CommRing R] [IsDomain R] {w : ℕ} (hw : 2 ≤ w)
    {g : List R} (hlen : g.length = 2 * w + 1) (hnz : ∀ x ∈ g, x ≠ 0)
    (htr : continuantMat g 0 0 + continuantMat g 1 1 = C g.prod) :
    HasExactGirth (DGraph (4 * w - 3) R) (4 * w + 2) ∧
    HasExactGirth (DGraph (4 * w - 2) R) (4 * w + 2) ∧
    HasExactGirth (DGraph (8 * w - 1) R) (8 * w + 4) ∧
    HasExactGirth (DGraph (8 * w) R) (8 * w + 4) ∧
    HasExactGirth (DGraph (16 * w + 3) R) (16 * w + 8) := by
  have hbase := exact_girth_of_periodic_continuant (s := w - 1) (by omega)
    (by omega : g.length = 2 * (w - 1) + 3) hnz htr
  have hprop := prop_8w_lift (by omega : 1 ≤ w) hlen hnz htr
  have hc8w := hprop.2.2.2.2.1
  have hlen8w : (interleaveLift (g ++ g)).length = 8 * w + 4 := by
    rw [interleaveLift_length]; simp [hlen]; omega
  have hlift2 := exact_girth_pair_and_lift_even (t := 4 * w) (by omega)
    (by omega : (interleaveLift (g ++ g)).length = 2 * (4 * w) + 4)
    (by have h := hc8w; rwa [show 8 * w = 2 * (4 * w) by omega] at h)
  refine ⟨?_, ?_, hprop.2.2.2.2.2.2.1, hprop.2.2.2.2.2.2.2, ?_⟩
  · have h := hbase.1
    rw [show 4 * (w - 1) + 1 = 4 * w - 3 by omega, show 4 * (w - 1) + 6 = 4 * w + 2 by omega] at h
    exact h
  · have h := hbase.2
    rw [show 4 * (w - 1) + 2 = 4 * w - 2 by omega, show 4 * (w - 1) + 6 = 4 * w + 2 by omega] at h
    exact h
  · have h := hlift2.2.2
    rw [show 4 * (4 * w) + 3 = 16 * w + 3 by omega, show 4 * (4 * w) + 8 = 16 * w + 8 by omega] at h
    exact h

/-- **Theorem 9(a) of the companion paper (100% unconditional in pure-kernel Lean 4, zero external
hypotheses!):**
For EVERY finite field `F` with `|F| ≥ 4`, `D(k, F)` achieves the conjectured exact girth `g_k`
at ALL 8 new base dimensions `k ∈ {12, 13, 14, 20, 21, 22, 25, 26}`, their odd partners
`k ∈ {11, 19}`, AND all 11 lifted dimensions `k ∈ {27, 31, 32, 43, 47, 48, 55, 56, 67, 99, 115}`
(21 exact-girth theorems in total across every prime power `q ≥ 4`). -/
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
  classical
  have hch2 : (2 : F) = 0 → ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
    intro _
    have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
      have : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨c, _, hnot⟩
    exact ⟨c, fun h => hnot (by simp [h]), fun h => hnot (by simp [h])⟩
  have hch3 : (3 : F) = 0 → ∃ c : F, c ≠ 0 ∧ c ≠ 1 ∧ c + 1 ≠ 0 := by
    intro _
    have hlt : ({0, 1, -1} : Finset F).card < (Finset.univ : Finset F).card := by
      have : ({0, 1, -1} : Finset F).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
      rw [Finset.card_univ]; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨c, _, hnot⟩
    refine ⟨c, fun h => hnot (by simp [h]), fun h => hnot (by simp [h]), ?_⟩
    intro h; apply hnot
    have heq : c = -1 := by linear_combination h
    simp [heq]
  rcases exists_base_circuits_of_char_cases hch2 hch3 with
    ⟨⟨ω12, h12l, h12c⟩, ⟨g14, h14l, h14nz, h14tr⟩, ⟨ω20, h20l, h20c⟩,
     ⟨g22, h22l, h22nz, h22tr⟩, ⟨g26, h26l, h26nz, h26tr⟩⟩
  have r12 := exact_girth_pair_and_lift_even (t := 6) (by omega) h12l h12c
  have r14 := exact_girth_periodic_and_two_lifts (w := 4) (by omega) h14l h14nz h14tr
  have r20 := exact_girth_pair_and_lift_even (t := 10) (by omega) h20l h20c
  have r22 := exact_girth_periodic_and_two_lifts (w := 6) (by omega) h22l h22nz h22tr
  have r26 := exact_girth_periodic_and_two_lifts (w := 7) (by omega) h26l h26nz h26tr
  exact ⟨r12.1, r12.2.1, r14.1, r14.2.1, r20.1, r20.2.1, r22.1, r22.2.1, r26.1, r26.2.1,
    r12.2.2, r14.2.2.1, r14.2.2.2.1, r20.2.2, r22.2.2.1, r22.2.2.2.1, r26.2.2.1, r26.2.2.2.1,
    r14.2.2.2.2, r22.2.2.2.2, r26.2.2.2.2⟩

/-- Same 21 exact-girth theorems of **Theorem 9(a)** over EVERY infinite field `F`. -/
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
  classical
  have hch2 : (2 : F) = 0 → ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
    intro _
    rcases Infinite.exists_notMem_finset ({0, 1} : Finset F) with ⟨c, hnot⟩
    exact ⟨c, fun h => hnot (by simp [h]), fun h => hnot (by simp [h])⟩
  have hch3 : (3 : F) = 0 → ∃ c : F, c ≠ 0 ∧ c ≠ 1 ∧ c + 1 ≠ 0 := by
    intro _
    rcases Infinite.exists_notMem_finset ({0, 1, -1} : Finset F) with ⟨c, hnot⟩
    refine ⟨c, fun h => hnot (by simp [h]), fun h => hnot (by simp [h]), ?_⟩
    intro h
    apply hnot
    have heq : c = -1 := by linear_combination h
    simp [heq]
  rcases exists_base_circuits_of_char_cases hch2 hch3 with
    ⟨⟨ω12, h12l, h12c⟩, ⟨g14, h14l, h14nz, h14tr⟩, ⟨ω20, h20l, h20c⟩,
     ⟨g22, h22l, h22nz, h22tr⟩, ⟨g26, h26l, h26nz, h26tr⟩⟩
  have r12 := exact_girth_pair_and_lift_even (t := 6) (by omega) h12l h12c
  have r14 := exact_girth_periodic_and_two_lifts (w := 4) (by omega) h14l h14nz h14tr
  have r20 := exact_girth_pair_and_lift_even (t := 10) (by omega) h20l h20c
  have r22 := exact_girth_periodic_and_two_lifts (w := 6) (by omega) h22l h22nz h22tr
  have r26 := exact_girth_periodic_and_two_lifts (w := 7) (by omega) h26l h26nz h26tr
  exact ⟨r12.1, r12.2.1, r14.1, r14.2.1, r20.1, r20.2.1, r22.1, r22.2.1, r26.1, r26.2.1,
    r12.2.2, r14.2.2.1, r14.2.2.2.1, r20.2.2, r22.2.2.1, r22.2.2.2.1, r26.2.2.1, r26.2.2.2.1,
    r14.2.2.2.2, r22.2.2.2.2, r26.2.2.2.2⟩

/-- **Proposition 10 concrete `3`-smooth integer lift corollary**:
over every integral domain `R` with `(2 : R) ≠ 0` and `(3 : R) ≠ 0` (every finite field of
characteristic `p ≥ 5` and every characteristic-0 integral domain), our `3`-smooth witnesses at
`k ∈ {14, 18, 22, 26}` (`w ∈ {4, 5, 6, 7}`) lift unconditionally to
`k ∈ {31, 32, 39, 40, 47, 48, 55, 56, 67, 83, 99, 115}`. -/
theorem prop10_three_smooth_lifts (R : Type*) [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) :
    HasExactGirth (DGraph 31 R) 36 ∧ HasExactGirth (DGraph 32 R) 36 ∧
    HasExactGirth (DGraph 39 R) 44 ∧ HasExactGirth (DGraph 40 R) 44 ∧
    HasExactGirth (DGraph 47 R) 52 ∧ HasExactGirth (DGraph 48 R) 52 ∧
    HasExactGirth (DGraph 55 R) 60 ∧ HasExactGirth (DGraph 56 R) 60 ∧
    HasExactGirth (DGraph 67 R) 72 ∧ HasExactGirth (DGraph 83 R) 88 ∧
    HasExactGirth (DGraph 99 R) 104 ∧ HasExactGirth (DGraph 115 R) 120 := by
  let f : ℤ →+* R := Int.castRingHom R
  have hsm14 : ∀ z ∈ witZ_k14, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ) := by decide
  have hsm18 : ∀ z ∈ witZ_k18, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ) := by decide
  have hsm22 : ∀ z ∈ witZ_k22, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ) := by decide
  have hsm26 : ∀ z ∈ witZ_k26, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ) := by decide
  have hnz : ∀ (w : List ℤ),
      (∀ z ∈ w, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ)) →
      ∀ x ∈ w.map f, x ≠ 0 := by
    intro w hw x hx
    rcases List.mem_map.1 hx with ⟨z, hz, rfl⟩
    exact int_cast_ne_zero_of_three_smooth h2 h3 (hw z hz)
  have r14 := exact_girth_periodic_and_two_lifts (w := 4) (by omega)
    (by simp [witZ_k14]) (hnz witZ_k14 hsm14) (continuantMat_trace_map f (s := 3) rfl witZ_k14_trace)
  have r18 := exact_girth_periodic_and_two_lifts (w := 5) (by omega)
    (by simp [witZ_k18]) (hnz witZ_k18 hsm18) (continuantMat_trace_map f (s := 4) rfl witZ_k18_trace)
  have r22 := exact_girth_periodic_and_two_lifts (w := 6) (by omega)
    (by simp [witZ_k22]) (hnz witZ_k22 hsm22) (continuantMat_trace_map f (s := 5) rfl witZ_k22_trace)
  have r26 := exact_girth_periodic_and_two_lifts (w := 7) (by omega)
    (by simp [witZ_k26]) (hnz witZ_k26 hsm26) (continuantMat_trace_map f (s := 6) rfl witZ_k26_trace)
  exact ⟨r14.2.2.1, r14.2.2.2.1, r18.2.2.1, r18.2.2.2.1, r22.2.2.1, r22.2.2.2.1,
    r26.2.2.1, r26.2.2.2.1, r14.2.2.2.2, r18.2.2.2.2, r22.2.2.2.2, r26.2.2.2.2⟩

/-! ### Part 3: Theorem 9(b) (`k = 17, 18`, Girth 22 Across All Non-Excluded Regimes) -/

/-! #### Computable `𝔽₉` (`i² + 1 = 0` in char 3), `𝔽₂₇` (`x³ - x + 1 = 0` in char 3), and `Cyc11` -/

abbrev F9Elem := ZMod 3 × ZMod 3
def f9Add (a b : F9Elem) : F9Elem := (a.1 + b.1, a.2 + b.2)
def f9Mul (a b : F9Elem) : F9Elem := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def f9Eval {F : Type*} [CommRing F] (i : F) (a : F9Elem) : F := (a.1.val : F) + (a.2.val : F) * i

lemma f9Eval_add {F : Type*} [CommRing F] [CharP F 3] (i : F) (a b : F9Elem) :
    f9Eval i (f9Add a b) = f9Eval i a + f9Eval i b := by
  simp only [f9Eval, f9Add, zmod_cast_add]; ring

lemma f9Eval_mul {F : Type*} [CommRing F] [CharP F 3] {i : F} (hi : i ^ 2 + 1 = 0)
    (a b : F9Elem) : f9Eval i (f9Mul a b) = f9Eval i a * f9Eval i b := by
  have hsub : ∀ x y : ZMod 3, (((x - y).val : ℕ) : F) = (x.val : F) - (y.val : F) := by
    intro x y
    rw [sub_eq_add_neg, zmod_cast_add, zmod_cast_neg, sub_eq_add_neg]
  simp only [f9Eval, f9Mul, hsub, zmod_cast_add, zmod_cast_mul]
  linear_combination -(a.2.val : F) * (b.2.val : F) * hi

def witF9_k18 : List F9Elem :=
  [(1, 0), (1, 0), (1, 0), (1, 0), (1, 1), (0, 1), (1, 1), (1, 0), (1, 2), (0, 2), (1, 2)]

def checkF9_k18 : Bool :=
  (List.range 5).all fun j =>
    f9Add (rhoOp (0, 0) (1, 0) f9Add f9Mul (j + 1) witF9_k18)
      (rhoOp (0, 0) (1, 0) f9Add f9Mul j witF9_k18.tail.dropLast) == (0, 0)

lemma witF9_k18_chk : checkF9_k18 = true := by decide

abbrev F27Elem := ZMod 3 × ZMod 3 × ZMod 3
def f27Add (a b : F27Elem) : F27Elem := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def f27Mul (a b : F27Elem) : F27Elem :=
  let c0 := a.1 * b.1
  let c1 := a.1 * b.2.1 + a.2.1 * b.1
  let c2 := a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1
  let c3 := a.2.1 * b.2.2 + a.2.2 * b.2.1
  let c4 := a.2.2 * b.2.2
  (c0 + 2 * c3, c1 + c3 + 2 * c4, c2 + c4)
def f27Eval {F : Type*} [CommRing F] (x : F) (a : F27Elem) : F :=
  (a.1.val : F) + (a.2.1.val : F) * x + (a.2.2.val : F) * x ^ 2

lemma f27Eval_add {F : Type*} [CommRing F] [CharP F 3] (x : F) (a b : F27Elem) :
    f27Eval x (f27Add a b) = f27Eval x a + f27Eval x b := by
  simp only [f27Eval, f27Add, zmod_cast_add]; ring

lemma f27Eval_mul {F : Type*} [CommRing F] [CharP F 3] {x : F} (hx : x ^ 3 - x + 1 = 0)
    (a b : F27Elem) : f27Eval x (f27Mul a b) = f27Eval x a * f27Eval x b := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have h2val : ((2 : ZMod 3).val : F) = 2 := by
    rw [show (2 : ZMod 3).val = 2 by decide]; norm_num
  simp only [f27Eval, f27Mul, zmod_cast_add, zmod_cast_mul, h2val]
  linear_combination
    -((a.2.1.val : F) * (b.2.2.val : F) + (a.2.2.val : F) * (b.2.1.val : F)) * (hx - h3) -
    (a.2.2.val : F) * (b.2.2.val : F) * x * (hx - h3)

def witF27_k18 : List F27Elem :=
  [(1, 0, 0), (1, 0, 0), (0, 1, 0), (0, 1, 0), (0, 1, 0), (2, 0, 0),
   (1, 1, 0), (2, 2, 0), (1, 2, 0), (2, 2, 0), (2, 2, 0)]

def checkF27_k18 : Bool :=
  (List.range 5).all fun j =>
    f27Add (rhoOp (0, 0, 0) (1, 0, 0) f27Add f27Mul (j + 1) witF27_k18)
      (rhoOp (0, 0, 0) (1, 0, 0) f27Add f27Mul j witF27_k18.tail.dropLast) == (0, 0, 0)

lemma witF27_k18_chk : checkF27_k18 = true := by decide

-- Computable `ℕ[ζ] / (ζ¹¹ - 1)` for the 11th-root-of-unity witness `[1, ζ, ζ², ..., ζ¹⁰]`
structure Cyc11 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ

def cyc11Zero : Cyc11 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def cyc11One : Cyc11 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def cyc11Add (a b : Cyc11) : Cyc11 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5,
   a.c6 + b.c6, a.c7 + b.c7, a.c8 + b.c8, a.c9 + b.c9, a.c10 + b.c10⟩
def cyc11Shift1 (x : Cyc11) : Cyc11 :=
  ⟨x.c10, x.c0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7, x.c8, x.c9⟩
def cyc11Shift : ℕ → Cyc11 → Cyc11
  | 0, x => x
  | k + 1, x => cyc11Shift1 (cyc11Shift k x)
def cyc11IsConst (x : Cyc11) : Bool :=
  x.c1 == x.c0 && x.c2 == x.c0 && x.c3 == x.c0 && x.c4 == x.c0 && x.c5 == x.c0 &&
  x.c6 == x.c0 && x.c7 == x.c0 && x.c8 == x.c0 && x.c9 == x.c0 && x.c10 == x.c0

def cyc11Eval {F : Type*} [CommRing F] (ζ : F) (x : Cyc11) : F :=
  (x.c0 : F) + (x.c1 : F) * ζ + (x.c2 : F) * ζ ^ 2 + (x.c3 : F) * ζ ^ 3 +
  (x.c4 : F) * ζ ^ 4 + (x.c5 : F) * ζ ^ 5 + (x.c6 : F) * ζ ^ 6 + (x.c7 : F) * ζ ^ 7 +
  (x.c8 : F) * ζ ^ 8 + (x.c9 : F) * ζ ^ 9 + (x.c10 : F) * ζ ^ 10

lemma cyc11Eval_add {F : Type*} [CommRing F] (ζ : F) (a b : Cyc11) :
    cyc11Eval ζ (cyc11Add a b) = cyc11Eval ζ a + cyc11Eval ζ b := by
  simp only [cyc11Eval, cyc11Add, Nat.cast_add]; ring

lemma cyc11Eval_shift1 {F : Type*} [CommRing F] {ζ : F} (hζ11 : ζ ^ 11 = 1) (x : Cyc11) :
    cyc11Eval ζ (cyc11Shift1 x) = ζ * cyc11Eval ζ x := by
  simp only [cyc11Eval, cyc11Shift1]
  linear_combination -(x.c10 : F) * hζ11

lemma cyc11Eval_shift {F : Type*} [CommRing F] {ζ : F} (hζ11 : ζ ^ 11 = 1) :
    ∀ (k : ℕ) (x : Cyc11), cyc11Eval ζ (cyc11Shift k x) = ζ ^ k * cyc11Eval ζ x
  | 0, x => by simp [cyc11Shift]
  | k + 1, x => by
    rw [cyc11Shift, cyc11Eval_shift1 hζ11, cyc11Eval_shift hζ11 k x, pow_succ', mul_assoc]

lemma cyc11Eval_eq_zero_of_isConst {F : Type*} [CommRing F] [IsDomain F]
    {ζ : F} (hζ11 : ζ ^ 11 = 1) (hζ1 : ζ ≠ 1) {x : Cyc11} (hc : cyc11IsConst x = true) :
    cyc11Eval ζ x = 0 := by
  simp only [cyc11IsConst, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  have hsum : (1 : F) + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 + ζ ^ 10 = 0 := by
    have hmul : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 + ζ ^ 10) = 0 := by
      linear_combination hζ11
    exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hζ1)
  simp only [cyc11Eval, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  linear_combination (x.c0 : F) * hsum

def rhoCyc11 : ℕ → List ℕ → Cyc11
  | 0, [] => cyc11One
  | _ + 1, [] => cyc11Zero
  | 0, [k] => cyc11Shift k cyc11One
  | _ + 1, [_] => cyc11Zero
  | 0, a :: b :: ws => cyc11Shift a (rhoCyc11 0 (b :: ws))
  | r + 1, a :: b :: ws => cyc11Add (cyc11Shift a (rhoCyc11 (r + 1) (b :: ws))) (rhoCyc11 r ws)

lemma eval_rhoCyc11 {F : Type*} [CommRing F] {ζ : F} (hζ11 : ζ ^ 11 = 1) :
    ∀ (r : ℕ) (w : List ℕ), cyc11Eval ζ (rhoCyc11 r w) = rho r (w.map (ζ ^ ·))
  | 0, [] => by simp [rhoCyc11, rho, cyc11Eval, cyc11One]
  | _ + 1, [] => by simp [rhoCyc11, rho, cyc11Eval, cyc11Zero]
  | 0, [k] => by
    rw [rhoCyc11, cyc11Eval_shift hζ11]
    simp [rho, cyc11Eval, cyc11One]
  | _ + 1, [_] => by simp [rhoCyc11, rho, cyc11Eval, cyc11Zero]
  | 0, a :: b :: ws => by
    simp only [rhoCyc11, List.map_cons, rho, cyc11Eval_shift hζ11]
    rw [← List.map_cons, eval_rhoCyc11 hζ11 0 (b :: ws)]
  | r + 1, a :: b :: ws => by
    simp only [rhoCyc11, List.map_cons, rho, cyc11Eval_add, cyc11Eval_shift hζ11]
    rw [← List.map_cons, eval_rhoCyc11 hζ11 (r + 1) (b :: ws), eval_rhoCyc11 hζ11 r ws]

def witCyc11_k18 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def checkCyc11_k18 : Bool :=
  (List.range 5).all fun j =>
    cyc11IsConst (cyc11Add (rhoCyc11 (j + 1) witCyc11_k18)
      (rhoCyc11 j witCyc11_k18.tail.dropLast))

lemma witCyc11_k18_chk : checkCyc11_k18 = true := by decide

/-- **Theorem 9(b) (algebraic regimes)**: `girth D(17, F) = girth D(18, F) = 22` holds over
every finite field `F` with `|F| ≥ 4` satisfying ANY of:
1. `char F ≠ 2, 3` (`p ≥ 5`),
2. `char F = 2` (`q = 2^m ≥ 4`),
3. `char F = 3` and `∃ i : F, i² + 1 = 0` (`q = 3^{2j}`),
4. `char F = 3` and `∃ x : F, x³ - x + 1 = 0` (`q = 3^{3j}`),
5. `∃ ζ : F, ζ¹¹ = 1 ∧ ζ ≠ 1` (`11 ∣ (q - 1)`, including `q = 3^{5j}`). -/
theorem thm9b_k17_k18_regimes (F : Type*) [Field F] [Fintype F] (hcard : 4 ≤ Fintype.card F)
    (hreg :
      ((2 : F) ≠ 0 ∧ (3 : F) ≠ 0) ∨
      (2 : F) = 0 ∨
      ((3 : F) = 0 ∧ ∃ i : F, i ^ 2 + 1 = 0) ∨
      ((3 : F) = 0 ∧ ∃ x : F, x ^ 3 - x + 1 = 0) ∨
      (∃ ζ : F, ζ ^ 11 = 1 ∧ ζ ≠ 1)) :
    HasExactGirth (DGraph 17 F) 22 ∧ HasExactGirth (DGraph 18 F) 22 := by
  classical
  rcases hreg with ⟨h2, h3⟩ | h2 | ⟨h3, i, hi⟩ | ⟨h3, x, hx⟩ | ⟨ζ, hζ11, hζ1⟩
  · -- Regime 1: `p ≥ 5`
    let f : ℤ →+* F := Int.castRingHom F
    have hsm18 : ∀ z ∈ witZ_k18, z ∈ ([1, -1, 2, -2, 3, -3, 4, -4, 6, -6] : List ℤ) := by decide
    have hnz : ∀ y ∈ witZ_k18.map f, y ≠ 0 := by
      intro y hy; rcases List.mem_map.1 hy with ⟨z, hz, rfl⟩
      exact int_cast_ne_zero_of_three_smooth h2 h3 (hsm18 z hz)
    exact exact_girth_of_periodic_continuant (s := 4) (by omega)
      (by simp [witZ_k18]) hnz (continuantMat_trace_map f (s := 4) rfl witZ_k18_trace)
  · -- Regime 2: `p = 2`
    have : CharP F 2 := by rw [CharP.charP_iff_prime_eq_zero Nat.prime_two]; simpa using h2
    have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
      have : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨c, _, hnot⟩
    have hc0 : c ≠ 0 := fun h => hnot (by simp [h])
    have hc1 : c ≠ 1 := fun h => hnot (by simp [h])
    have hmem18 : ∀ p ∈ witF2_k18, p ∈ ([pz2_1, pz2_c, pz2_cp1] : List (PolyZMod 2)) := by decide
    have hnz : ∀ y ∈ witF2_k18.map (pzEval c), y ≠ 0 := by
      intro y hy; rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩
      exact pz2_eval_ne_zero hc0 hc1 (hmem18 p hp)
    exact exact_girth_of_periodic_continuant (s := 4) (by omega)
      (by simp [witF2_k18]) hnz (trace_of_checkPolyPer (s := 4) rfl witF2_k18_chk c)
  · -- Regime 3: `char F = 3` and `i² + 1 = 0` (`𝔽₉ ⊆ F`)
    have : CharP F 3 := by rw [CharP.charP_iff_prime_eq_zero Nat.prime_three]; simpa using h3
    have h2eq : (2 : F) = -1 := by linear_combination h3
    have hi0 : i ≠ 0 := by intro h; rw [h] at hi; norm_num at hi
    have hi1 : i ≠ 1 := by
      intro h; rw [h] at hi; norm_num at hi
      exact one_ne_zero (by linear_combination h3 - hi : (1 : F) = 0)
    have him1 : i ≠ -1 := by
      intro h; rw [h] at hi; norm_num at hi
      exact one_ne_zero (by linear_combination h3 - hi : (1 : F) = 0)
    have hmem_all : ∀ a ∈ witF9_k18,
        a ∈ ([(1, 0), (1, 1), (0, 1), (1, 2), (0, 2)] : List F9Elem) := by decide
    have hnz : ∀ y ∈ witF9_k18.map (f9Eval i), y ≠ 0 := by
      intro y hy
      rcases List.mem_map.1 hy with ⟨a, ha, rfl⟩
      have hmem := hmem_all a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · simp [f9Eval]
      · simp only [f9Eval, ZMod.val_one, Nat.cast_one, one_mul]
        intro h; exact him1 (by linear_combination h)
      · simp only [f9Eval, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, zero_add,
          one_mul]
        exact hi0
      · simp only [f9Eval, ZMod.val_one, show (2 : ZMod 3).val = 2 by decide, Nat.cast_one,
          Nat.cast_ofNat, h2eq]
        intro h; exact hi1 (by linear_combination -h)
      · simp only [f9Eval, ZMod.val_zero, show (2 : ZMod 3).val = 2 by decide, Nat.cast_zero,
          Nat.cast_ofNat, zero_add, h2eq]
        intro h; exact hi0 (by linear_combination -h)
    have htr : continuantMat (witF9_k18.map (f9Eval i)) 0 0 +
        continuantMat (witF9_k18.map (f9Eval i)) 1 1 = C (witF9_k18.map (f9Eval i)).prod := by
      rw [continuantMat_trace_iff_rho (s := 4) (by simp [witF9_k18])]
      intro r hr1 hr2
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      have hchk := witF9_k18_chk
      simp only [checkF9_k18, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
      have hj := congrArg (f9Eval i) (hchk j (by omega))
      have h0 : f9Eval i (0, 0) = 0 := by simp [f9Eval]
      have h1 : f9Eval i (1, 0) = 1 := by simp [f9Eval]
      rw [f9Eval_add,
        eval_rhoOp (0, 0) (1, 0) f9Add f9Mul (f9Eval i) h0 h1 (f9Eval_add i) (f9Eval_mul hi) (j + 1) witF9_k18,
        eval_rhoOp (0, 0) (1, 0) f9Add f9Mul (f9Eval i) h0 h1 (f9Eval_add i) (f9Eval_mul hi) j witF9_k18.tail.dropLast,
        h0] at hj
      have htdl : (witF9_k18.map (f9Eval i)).tail.dropLast = witF9_k18.tail.dropLast.map (f9Eval i) := by
        rw [← List.map_tail, ← List.map_dropLast]
      rw [htdl, Nat.add_sub_cancel]
      exact hj
    exact exact_girth_of_periodic_continuant (s := 4) (by omega) (by simp [witF9_k18]) hnz htr
  · -- Regime 4: `char F = 3` and `x³ - x + 1 = 0` (`𝔽₂₇ ⊆ F`)
    have : CharP F 3 := by rw [CharP.charP_iff_prime_eq_zero Nat.prime_three]; simpa using h3
    have h2eq : (2 : F) = -1 := by linear_combination h3
    have hx0 : x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
    have hx1 : x ≠ 1 := by intro h; rw [h] at hx; norm_num at hx
    have hxm1 : x ≠ -1 := by intro h; rw [h] at hx; norm_num at hx
    have hmem_all : ∀ a ∈ witF27_k18,
        a ∈ ([(1, 0, 0), (0, 1, 0), (2, 0, 0), (1, 1, 0), (2, 2, 0), (1, 2, 0)] : List F27Elem) := by
      decide
    have hnz : ∀ y ∈ witF27_k18.map (f27Eval x), y ≠ 0 := by
      intro y hy
      rcases List.mem_map.1 hy with ⟨a, ha, rfl⟩
      have hmem := hmem_all a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [f27Eval]
      · simp [f27Eval, hx0]
      · simp only [f27Eval, ZMod.val_zero, show (2 : ZMod 3).val = 2 by decide, Nat.cast_zero,
          Nat.cast_ofNat, zero_mul, add_zero, h2eq]
        exact neg_ne_zero.2 one_ne_zero
      · simp only [f27Eval, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, zero_mul,
          add_zero, one_mul]
        intro h; exact hxm1 (by linear_combination h)
      · simp only [f27Eval, ZMod.val_zero, show (2 : ZMod 3).val = 2 by decide, Nat.cast_zero,
          Nat.cast_ofNat, zero_mul, add_zero, h2eq]
        intro h; exact hxm1 (by linear_combination -h)
      · simp only [f27Eval, ZMod.val_zero, ZMod.val_one, show (2 : ZMod 3).val = 2 by decide,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, h2eq]
        intro h; exact hx1 (by linear_combination -h)
    have htr : continuantMat (witF27_k18.map (f27Eval x)) 0 0 +
        continuantMat (witF27_k18.map (f27Eval x)) 1 1 = C (witF27_k18.map (f27Eval x)).prod := by
      rw [continuantMat_trace_iff_rho (s := 4) (by simp [witF27_k18])]
      intro r hr1 hr2
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      have hchk := witF27_k18_chk
      simp only [checkF27_k18, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
      have hj := congrArg (f27Eval x) (hchk j (by omega))
      have h0 : f27Eval x (0, 0, 0) = 0 := by simp [f27Eval]
      have h1 : f27Eval x (1, 0, 0) = 1 := by simp [f27Eval]
      rw [f27Eval_add,
        eval_rhoOp (0, 0, 0) (1, 0, 0) f27Add f27Mul (f27Eval x) h0 h1 (f27Eval_add x) (f27Eval_mul hx) (j + 1) witF27_k18,
        eval_rhoOp (0, 0, 0) (1, 0, 0) f27Add f27Mul (f27Eval x) h0 h1 (f27Eval_add x) (f27Eval_mul hx) j witF27_k18.tail.dropLast,
        h0] at hj
      have htdl : (witF27_k18.map (f27Eval x)).tail.dropLast = witF27_k18.tail.dropLast.map (f27Eval x) := by
        rw [← List.map_tail, ← List.map_dropLast]
      rw [htdl, Nat.add_sub_cancel]
      exact hj
    exact exact_girth_of_periodic_continuant (s := 4) (by omega) (by simp [witF27_k18]) hnz htr
  · -- Regime 5: 11th root of unity (`ζ¹¹ = 1 ∧ ζ ≠ 1`, including `q = 3^{5j}`)
    have hζ0 : ζ ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at hζ11; exact zero_ne_one hζ11
    have hnz : ∀ y ∈ witCyc11_k18.map (ζ ^ ·), y ≠ 0 := by
      intro y hy
      rcases List.mem_map.1 hy with ⟨k, _, rfl⟩
      exact pow_ne_zero k hζ0
    have htr : continuantMat (witCyc11_k18.map (ζ ^ ·)) 0 0 +
        continuantMat (witCyc11_k18.map (ζ ^ ·)) 1 1 =
        C (witCyc11_k18.map (ζ ^ ·)).prod := by
      rw [continuantMat_trace_iff_rho (s := 4) (by simp [witCyc11_k18])]
      intro r hr1 hr2
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      have hchk := witCyc11_k18_chk
      simp only [checkCyc11_k18, List.all_eq_true, List.mem_range] at hchk
      have hj := cyc11Eval_eq_zero_of_isConst hζ11 hζ1 (hchk j (by omega))
      rw [cyc11Eval_add, eval_rhoCyc11 hζ11 (j + 1) witCyc11_k18,
        eval_rhoCyc11 hζ11 j witCyc11_k18.tail.dropLast] at hj
      have htdl : (witCyc11_k18.map (ζ ^ ·)).tail.dropLast =
          witCyc11_k18.tail.dropLast.map (ζ ^ ·) := by
        rw [← List.map_tail, ← List.map_dropLast]
      rw [htdl, Nat.add_sub_cancel]
      exact hj
    exact exact_girth_of_periodic_continuant (s := 4) (by omega) (by simp [witCyc11_k18]) hnz htr

/-- **Theorem 9(b) (exact prime-power exclusion form matching Draft 4)**:
For EVERY finite field `F` with `4 ≤ |F|`, if `F` is NOT of order `3^m` with `Nat.Coprime m 30`
(i.e. whenever `char F ≠ 3`, or `|F| = 3^m` with `2 ∣ m ∨ 3 ∣ m ∨ 5 ∣ m`), then
`HasExactGirth (DGraph 17 F) 22 ∧ HasExactGirth (DGraph 18 F) 22`. -/
theorem thm9b_k17_k18_except_gcd_30 (F : Type*) [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F)
    (hnot : ¬ ((3 : F) = 0 ∧ ∃ m : ℕ, Fintype.card F = 3 ^ m ∧ Nat.Coprime m 30)) :
    HasExactGirth (DGraph 17 F) 22 ∧ HasExactGirth (DGraph 18 F) 22 := by
  classical
  by_cases h2 : (2 : F) = 0
  · exact thm9b_k17_k18_regimes F hcard (Or.inr (Or.inl h2))
  · by_cases h3 : (3 : F) = 0
    · have : CharP F 3 := by rw [CharP.charP_iff_prime_eq_zero Nat.prime_three]; simpa using h3
      rcases FiniteField.card F 3 with ⟨m, _, hm⟩
      have hm_pos : 1 ≤ (m : ℕ) := m.pos
      have hncop : ¬ Nat.Coprime (m : ℕ) 30 := fun h => hnot ⟨h3, m, hm, h⟩
      -- `¬ Coprime m 30` implies `2 ∣ m ∨ 3 ∣ m ∨ 5 ∣ m`
      have hdvd235 : 2 ∣ (m : ℕ) ∨ 3 ∣ (m : ℕ) ∨ 5 ∣ (m : ℕ) := by
        by_contra hnone
        push Not at hnone
        rcases hnone with ⟨hn2, hn3, hn5⟩
        apply hncop
        rw [show (30 : ℕ) = 2 * 3 * 5 by decide]
        exact (Nat.Coprime.mul_right
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hn2).symm
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hn3).symm).mul_right
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2 hn5).symm
      have hcard_units : Fintype.card Fˣ = 3 ^ (m : ℕ) - 1 := by
        rw [Fintype.card_units, hm]
      obtain ⟨gen, hgen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
      have hord_gen : orderOf gen = Fintype.card Fˣ := by
        rwa [Nat.card_eq_fintype_card] at hgen
      rcases hdvd235 with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · -- `2 ∣ m`: `4 ∣ 3^m - 1`, so `Fˣ` has an element of order `4`, giving `i² + 1 = 0`!
        have hj1 : 1 ≤ j := by omega
        have hdvd4 : 4 ∣ Fintype.card Fˣ := by
          rw [hcard_units, hj, pow_mul]
          have h1 : (3 ^ 2 - 1) ∣ ((3 ^ 2) ^ j - 1) := by
            have := Nat.sub_dvd_pow_sub_pow (3 ^ 2) 1 j
            rwa [one_pow] at this
          exact dvd_trans (by decide : 4 ∣ 3 ^ 2 - 1) h1
        rcases hdvd4 with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          have := Fintype.card_pos (α := Fˣ); omega
        let u : Fˣ := gen ^ q
        have hu4 : (u : F) ^ 4 = 1 := by
          have : u ^ 4 = 1 := by
            change (gen ^ q) ^ 4 = 1
            rw [← pow_mul, mul_comm, ← hq]
            exact pow_card_eq_one
          simpa using congrArg Units.val this
        have hu2_ne : (u : F) ^ 2 ≠ 1 := by
          intro h
          have hu2 : gen ^ (q * 2) = 1 := by
            have : u ^ 2 = 1 := Units.ext (by simpa using h)
            change (gen ^ q) ^ 2 = 1 at this
            rwa [← pow_mul] at this
          have hle := orderOf_le_of_pow_eq_one (by omega : 0 < q * 2) hu2
          omega
        have hi : (u : F) ^ 2 + 1 = 0 := by
          have hfac : ((u : F) ^ 2 - 1) * ((u : F) ^ 2 + 1) = 0 := by linear_combination hu4
          exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hu2_ne)
        exact thm9b_k17_k18_regimes F hcard (Or.inr (Or.inr (Or.inl ⟨h3, (u : F), hi⟩)))
      · -- `3 ∣ m`: `X^3 - X + 1 ∣ X^27 - X ∣ X^(3^(3j)) - X`, so `X^3 - X + 1` has a root in `F`!
        have hj1 : 1 ≤ j := by omega
        have hroot : ∃ x : F, x ^ 3 - x + 1 = 0 := by
          let f : Polynomial F := X ^ 3 - X + 1
          have h3p : (3 : Polynomial F) = 0 := by rw [← map_ofNat C 3, h3, map_zero]
          have hpow3 : ∀ A B : Polynomial F, (A + B) ^ 3 = A ^ 3 + B ^ 3 := fun A B => by
            linear_combination (A ^ 2 * B + A * B ^ 2) * h3p
          have hpow27 : ∀ A B : Polynomial F, (A + B) ^ 27 = A ^ 27 + B ^ 27 := fun A B => by
            rw [show (27 : ℕ) = 3 * 3 * 3 by decide, pow_mul, pow_mul, hpow3, hpow3, hpow3,
              ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          have hdvd27 : f ∣ (X ^ 27 - X : Polynomial F) := by
            have hX3 : (X : Polynomial F) ^ 3 = f + (X - 1) := by dsimp [f]; ring
            have hX9 : (X : Polynomial F) ^ 9 = f ^ 3 + f + (X + 1) := by
              rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, hX3, hpow3]
              have hsub3 : (X - 1 : Polynomial F) ^ 3 = X ^ 3 - 1 := by
                linear_combination hpow3 X (-1)
              rw [hsub3, hX3]
              linear_combination -h3p
            have hX27 : (X : Polynomial F) ^ 27 = (f ^ 3 + f) ^ 3 + f + X := by
              have hXp1 : (X + 1 : Polynomial F) ^ 3 = X ^ 3 + 1 := by
                simpa [one_pow] using hpow3 X 1
              rw [show (27 : ℕ) = 9 * 3 by decide, pow_mul, hX9, hpow3, hXp1, hX3]
              ring
            refine ⟨(f ^ 2 + 1) ^ 3 * f ^ 2 + 1, ?_⟩
            rw [hX27]
            ring
          have hdvd_iter : ∀ n : ℕ, 1 ≤ n →
              (X ^ 27 - X : Polynomial F) ∣ (X ^ (27 ^ n) - X : Polynomial F) := by
            intro n hn
            induction n with
            | zero => omega
            | succ n ih =>
              rcases Nat.eq_zero_or_pos n with rfl | hn1
              · simp
              · rcases ih hn1 with ⟨q, hq⟩
                have hstep : (X ^ (27 ^ (n + 1)) - X : Polynomial F) =
                    (X ^ (27 ^ n) - X) ^ 27 + (X ^ 27 - X) := by
                  have h1 : (X : Polynomial F) ^ (27 ^ n) = (X ^ (27 ^ n) - X) + X := by ring
                  rw [pow_succ, pow_mul, h1, hpow27]; ring
                rw [hstep, hq, mul_pow]
                exact ⟨(X ^ 27 - X) ^ 26 * q ^ 27 + 1, by ring⟩
          have hdvd_card : f ∣ (X ^ Fintype.card F - X : Polynomial F) := by
            rw [hm, hj, pow_mul, show 3 ^ 3 = 27 by decide]
            exact dvd_trans hdvd27 (hdvd_iter j hj1)
          have hsplits : f.Splits := by
            have hsp_all : (X ^ Fintype.card F - X : Polynomial F).Splits := by
              rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
                Finset.card_val, Finset.card_univ,
                FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
            exact hsp_all.of_dvd (FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card) hdvd_card
          have hf_deg : f.natDegree ≠ 0 := by
            have hd : f.natDegree = 3 := by
              have hlt : (-X + 1 : Polynomial F).natDegree < (X ^ 3 : Polynomial F).natDegree := by
                rw [natDegree_X_pow]
                calc (-X + 1 : Polynomial F).natDegree
                  _ ≤ max (-X : Polynomial F).natDegree (1 : Polynomial F).natDegree := natDegree_add_le _ _
                  _ ≤ 1 := max_le (by simp) (by simp)
                  _ < 3 := by omega
              have heq : f = X ^ 3 + (-X + 1) := by dsimp [f]; ring
              rw [heq, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
            omega
          rcases hsplits.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne hf_deg) with ⟨x, hx⟩
          exact ⟨x, by simpa [f] using hx⟩
        rcases hroot with ⟨x, hx⟩
        exact thm9b_k17_k18_regimes F hcard (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, x, hx⟩))))
      · -- `5 ∣ m`: `11 ∣ 3^5 - 1 = 242 ∣ 3^m - 1`, so `Fˣ` has an element of order `11`!
        have hj1 : 1 ≤ j := by omega
        have hdvd11 : 11 ∣ Fintype.card Fˣ := by
          rw [hcard_units, hj, pow_mul]
          have h1 : (3 ^ 5 - 1) ∣ ((3 ^ 5) ^ j - 1) := by
            have := Nat.sub_dvd_pow_sub_pow (3 ^ 5) 1 j
            rwa [one_pow] at this
          exact dvd_trans (by decide : 11 ∣ 3 ^ 5 - 1) h1
        rcases hdvd11 with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          have := Fintype.card_pos (α := Fˣ); omega
        let u : Fˣ := gen ^ q
        have hu11 : (u : F) ^ 11 = 1 := by
          have : u ^ 11 = 1 := by
            change (gen ^ q) ^ 11 = 1
            rw [← pow_mul, mul_comm, ← hq]
            exact pow_card_eq_one
          simpa using congrArg Units.val this
        have hu1 : (u : F) ≠ 1 := by
          intro h
          have : gen ^ q = 1 := Units.ext h
          have hle := orderOf_le_of_pow_eq_one hq_pos this
          omega
        exact thm9b_k17_k18_regimes F hcard (Or.inr (Or.inr (Or.inr (Or.inr ⟨(u : F), hu11, hu1⟩))))
    · exact thm9b_k17_k18_regimes F hcard (Or.inl ⟨h2, h3⟩)

/-! ### Part 4: Theorem 9(c) — `k = 28` Barrier, Modulo-3 Obstruction, and Exponents `χ_k` -/

/-- Part (c1) of Theorem 9: in `D(28, ZMod 2)`, the all-ones circuit `(1)^32` closes as a
zero-edge circuit and `D(28, ZMod 2)` has exact girth `32`. -/
theorem thm9c_D28_binary :
    ZeroEdgeCircuit 28 (List.replicate 32 (1 : ZMod 2)) ∧
    HasExactGirth (DGraph 28 (ZMod 2)) 32 := by
  have h12 : ZeroEdgeCircuit 12 (List.replicate 16 (1 : ZMod 2)) := by
    have hb : witF2_k12.map (pzEval (0 : ZMod 2)) = List.replicate 8 (1 : ZMod 2) := by decide
    have hdiff := diff_of_checkPolyAnti (F := ZMod 2) (s := 3) (by omega) rfl witF2_k12_chk 0
    rw [hb] at hdiff
    have hc := zeroEdgeCircuit_antiperiodic (s := 3) (by omega) (by decide)
      (by intro x hx; rw [List.mem_replicate] at hx; rw [hx.2]; decide) hdiff
    have heq : List.replicate 8 (1 : ZMod 2) ++ (List.replicate 8 (1 : ZMod 2)).map (-·) =
        List.replicate 16 (1 : ZMod 2) := by decide
    rwa [heq] at hc
  have h28 := zeroEdgeCircuit_interleavePos_char2_8w_plus_4 (R := ZMod 2) (by decide)
    (w := 3) (by omega) h12
  have heq2 : interleavePos (List.replicate 16 (1 : ZMod 2)) = List.replicate 32 (1 : ZMod 2) := by
    decide
  rw [heq2] at h28
  exact ⟨h28, D2_girth_eq_32 (by omega) (by omega)⟩

/-! #### Pure-kernel `8 + 8` modulo-3 exhaustion for `k = 28` (`(𝔽₃ˣ)¹⁶`, ZERO `native_decide`) -/

/-- Compact `2 × 2` continuant matrix of degree `≤ 4` over `ZMod 3` (stored as `Fin 5 → ZMod 3`
for each of the 4 entries). -/
structure MatZ3 where
  a00 : Fin 5 → ZMod 3
  a01 : Fin 5 → ZMod 3
  a10 : Fin 5 → ZMod 3
  a11 : Fin 5 → ZMod 3

def matZ3One : MatZ3 :=
  { a00 := fun d => if d.val = 0 then 1 else 0
    a01 := fun _ => 0
    a10 := fun _ => 0
    a11 := fun d => if d.val = 0 then 1 else 0 }

def matZ3Step (w : ZMod 3) (M : MatZ3) : MatZ3 :=
  { a00 := fun d => w * M.a00 d + (if h : d.val = 0 then 0 else M.a10 ⟨d.val - 1, by omega⟩)
    a01 := fun d => w * M.a01 d + (if h : d.val = 0 then 0 else M.a11 ⟨d.val - 1, by omega⟩)
    a10 := M.a00
    a11 := M.a01 }

def matZ3OfList : List (ZMod 3) → MatZ3
  | [] => matZ3One
  | w :: ws => matZ3Step w (matZ3OfList ws)

lemma matZ3OfList_sound (ws : List (ZMod 3)) (d : Fin 5) :
    (matZ3OfList ws).a00 d = (continuantMat ws 0 0).coeff d.val ∧
    (matZ3OfList ws).a01 d = (continuantMat ws 0 1).coeff d.val ∧
    (matZ3OfList ws).a10 d = (continuantMat ws 1 0).coeff d.val ∧
    (matZ3OfList ws).a11 d = (continuantMat ws 1 1).coeff d.val := by
  induction ws generalizing d with
  | nil =>
    cases d with
    | mk v hv =>
      cases v with
      | zero => simp [matZ3OfList, matZ3One, continuantMat]
      | succ v => simp [matZ3OfList, matZ3One, continuantMat, coeff_one]
  | cons w ws ih =>
    simp only [matZ3OfList, matZ3Step, continuantMat, mat2_mul_apply, Umat_00, Umat_01, Umat_10,
      Umat_11, one_mul, zero_mul, add_zero]
    rcases ih d with ⟨h00, h01, h10, h11⟩
    refine ⟨?_, ?_, h00, h01⟩
    · rw [coeff_add, coeff_C_mul, h00]
      cases d with
      | mk v hv =>
        cases v with
        | zero => simp
        | succ v =>
          simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, coeff_X_mul]
          exact congrArg (w * _ + ·) (ih ⟨v, by omega⟩).2.2.1
    · rw [coeff_add, coeff_C_mul, h01]
      cases d with
      | mk v hv =>
        cases v with
        | zero => simp
        | succ v =>
          simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, coeff_X_mul]
          exact congrArg (w * _ + ·) (ih ⟨v, by omega⟩).2.2.2

/-- Compute `((L * R) 0 0 - (L * R) 1 1).coeff d` for `1 ≤ d ≤ 7` directly from `MatZ3`. -/
def diffCoeffAt (L R : MatZ3) (d : ℕ) : ZMod 3 :=
  match d with
  | 1 =>
    L.a00 0 * R.a00 1 + L.a00 1 * R.a00 0 + L.a01 0 * R.a10 1 + L.a01 1 * R.a10 0 -
      (L.a10 0 * R.a01 1 + L.a10 1 * R.a01 0 + L.a11 0 * R.a11 1 + L.a11 1 * R.a11 0)
  | 2 =>
    L.a00 0 * R.a00 2 + L.a00 1 * R.a00 1 + L.a00 2 * R.a00 0 +
      L.a01 0 * R.a10 2 + L.a01 1 * R.a10 1 + L.a01 2 * R.a10 0 -
      (L.a10 0 * R.a01 2 + L.a10 1 * R.a01 1 + L.a10 2 * R.a01 0 +
        L.a11 0 * R.a11 2 + L.a11 1 * R.a11 1 + L.a11 2 * R.a11 0)
  | 3 =>
    L.a00 0 * R.a00 3 + L.a00 1 * R.a00 2 + L.a00 2 * R.a00 1 + L.a00 3 * R.a00 0 +
      L.a01 0 * R.a10 3 + L.a01 1 * R.a10 2 + L.a01 2 * R.a10 1 + L.a01 3 * R.a10 0 -
      (L.a10 0 * R.a01 3 + L.a10 1 * R.a01 2 + L.a10 2 * R.a01 1 + L.a10 3 * R.a01 0 +
        L.a11 0 * R.a11 3 + L.a11 1 * R.a11 2 + L.a11 2 * R.a11 1 + L.a11 3 * R.a11 0)
  | 4 =>
    L.a00 0 * R.a00 4 + L.a00 1 * R.a00 3 + L.a00 2 * R.a00 2 + L.a00 3 * R.a00 1 + L.a00 4 * R.a00 0 +
      L.a01 0 * R.a10 4 + L.a01 1 * R.a10 3 + L.a01 2 * R.a10 2 + L.a01 3 * R.a10 1 + L.a01 4 * R.a10 0 -
      (L.a10 0 * R.a01 4 + L.a10 1 * R.a01 3 + L.a10 2 * R.a01 2 + L.a10 3 * R.a01 1 + L.a10 4 * R.a01 0 +
        L.a11 0 * R.a11 4 + L.a11 1 * R.a11 3 + L.a11 2 * R.a11 2 + L.a11 3 * R.a11 1 + L.a11 4 * R.a11 0)
  | 5 =>
    L.a00 1 * R.a00 4 + L.a00 2 * R.a00 3 + L.a00 3 * R.a00 2 + L.a00 4 * R.a00 1 +
      L.a01 1 * R.a10 4 + L.a01 2 * R.a10 3 + L.a01 3 * R.a10 2 + L.a01 4 * R.a10 1 -
      (L.a10 1 * R.a01 4 + L.a10 2 * R.a01 3 + L.a10 3 * R.a01 2 + L.a10 4 * R.a01 1 +
        L.a11 1 * R.a11 4 + L.a11 2 * R.a11 3 + L.a11 3 * R.a11 2 + L.a11 4 * R.a11 1)
  | 6 =>
    L.a00 2 * R.a00 4 + L.a00 3 * R.a00 3 + L.a00 4 * R.a00 2 +
      L.a01 2 * R.a10 4 + L.a01 3 * R.a10 3 + L.a01 4 * R.a10 2 -
      (L.a10 2 * R.a01 4 + L.a10 3 * R.a01 3 + L.a10 4 * R.a01 2 +
        L.a11 2 * R.a11 4 + L.a11 3 * R.a11 3 + L.a11 4 * R.a11 2)
  | 7 =>
    L.a00 3 * R.a00 4 + L.a00 4 * R.a00 3 + L.a01 3 * R.a10 4 + L.a01 4 * R.a10 3 -
      (L.a10 3 * R.a01 4 + L.a10 4 * R.a01 3 + L.a11 3 * R.a11 4 + L.a11 4 * R.a11 3)
  | _ => 0

/-- Returns `true` if `L * R` fails at least one degree `d ∈ {1..7}` (short-circuiting at `d = 1`). -/
def pairFailsK28 (L R : MatZ3) : Bool :=
  diffCoeffAt L R 1 != 0 || diffCoeffAt L R 2 != 0 || diffCoeffAt L R 3 != 0 ||
  diffCoeffAt L R 4 != 0 || diffCoeffAt L R 5 != 0 || diffCoeffAt L R 6 != 0 ||
  diffCoeffAt L R 7 != 0

/-- Strict evaluation helper forcing WHNF on `MatZ3` for fast pure-kernel `decide`. -/
def strictZ3Val (x : ZMod 3) : ZMod 3 :=
  if x == 0 then 0 else if x == 1 then 1 else 2

/-- Fast flat 20-element strict `Nat` (`0/1/2`) representation of `MatZ3` for blazing-fast
pure-kernel `decide` over all `32,768` normalized `(𝔽₃ˣ)¹⁶` tuples! -/
structure FastMat where
  a00_0 : Nat
  a00_1 : Nat
  a00_2 : Nat
  a00_3 : Nat
  a00_4 : Nat
  a01_0 : Nat
  a01_1 : Nat
  a01_2 : Nat
  a01_3 : Nat
  a01_4 : Nat
  a10_0 : Nat
  a10_1 : Nat
  a10_2 : Nat
  a10_3 : Nat
  a10_4 : Nat
  a11_0 : Nat
  a11_1 : Nat
  a11_2 : Nat
  a11_3 : Nat
  a11_4 : Nat

def fastOne : FastMat :=
  ⟨1, 0, 0, 0, 0,  0, 0, 0, 0, 0,  0, 0, 0, 0, 0,  1, 0, 0, 0, 0⟩

def fastStep (w : Nat) (M : FastMat) : FastMat :=
  ⟨(w * M.a00_0) % 3, (w * M.a00_1 + M.a10_0) % 3, (w * M.a00_2 + M.a10_1) % 3,
   (w * M.a00_3 + M.a10_2) % 3, (w * M.a00_4 + M.a10_3) % 3,
   (w * M.a01_0) % 3, (w * M.a01_1 + M.a11_0) % 3, (w * M.a01_2 + M.a11_1) % 3,
   (w * M.a01_3 + M.a11_2) % 3, (w * M.a01_4 + M.a11_3) % 3,
   M.a00_0, M.a00_1, M.a00_2, M.a00_3, M.a00_4,
   M.a01_0, M.a01_1, M.a01_2, M.a01_3, M.a01_4⟩

def fastOfBools : List Bool → FastMat
  | [] => fastOne
  | b :: bs => fastStep (if b then 2 else 1) (fastOfBools bs)

def fastPairFails (L R : FastMat) : Bool :=
  let d1 := (L.a00_0 * R.a00_1 + L.a00_1 * R.a00_0 + L.a01_1 * R.a10_0 +
    2 * (L.a10_0 * R.a01_1 + L.a11_1 * R.a11_0)) % 3
  if d1 != 0 then true else
  let d2 := (L.a00_0 * R.a00_2 + L.a00_1 * R.a00_1 + L.a00_2 * R.a00_0 +
    L.a01_1 * R.a10_1 + L.a01_2 * R.a10_0 +
    2 * (L.a10_0 * R.a01_2 + L.a10_1 * R.a01_1 + L.a11_1 * R.a11_1 + L.a11_2 * R.a11_0)) % 3
  if d2 != 0 then true else
  let d3 := (L.a00_0 * R.a00_3 + L.a00_1 * R.a00_2 + L.a00_2 * R.a00_1 + L.a00_3 * R.a00_0 +
    L.a01_1 * R.a10_2 + L.a01_2 * R.a10_1 + L.a01_3 * R.a10_0 +
    2 * (L.a10_0 * R.a01_3 + L.a10_1 * R.a01_2 + L.a10_2 * R.a01_1 +
      L.a11_1 * R.a11_2 + L.a11_2 * R.a11_1 + L.a11_3 * R.a11_0)) % 3
  if d3 != 0 then true else
  let d4 := (L.a00_0 * R.a00_4 + L.a00_1 * R.a00_3 + L.a00_2 * R.a00_2 + L.a00_3 * R.a00_1 + L.a00_4 * R.a00_0 +
    L.a01_1 * R.a10_3 + L.a01_2 * R.a10_2 + L.a01_3 * R.a10_1 + L.a01_4 * R.a10_0 +
    2 * (L.a10_0 * R.a01_4 + L.a10_1 * R.a01_3 + L.a10_2 * R.a01_2 + L.a10_3 * R.a01_1 +
      L.a11_1 * R.a11_3 + L.a11_2 * R.a11_2 + L.a11_3 * R.a11_1 + L.a11_4 * R.a11_0)) % 3
  if d4 != 0 then true else
  let d5 := (L.a00_1 * R.a00_4 + L.a00_2 * R.a00_3 + L.a00_3 * R.a00_2 + L.a00_4 * R.a00_1 +
    L.a01_1 * R.a10_4 + L.a01_2 * R.a10_3 + L.a01_3 * R.a10_2 + L.a01_4 * R.a10_1 +
    2 * (L.a10_1 * R.a01_4 + L.a10_2 * R.a01_3 + L.a10_3 * R.a01_2 + L.a10_4 * R.a01_1 +
      L.a11_1 * R.a11_4 + L.a11_2 * R.a11_3 + L.a11_3 * R.a11_2 + L.a11_4 * R.a11_1)) % 3
  if d5 != 0 then true else
  let d6 := (L.a00_2 * R.a00_4 + L.a00_3 * R.a00_3 + L.a00_4 * R.a00_2 +
    L.a01_2 * R.a10_4 + L.a01_3 * R.a10_3 + L.a01_4 * R.a10_2 +
    2 * (L.a10_2 * R.a01_4 + L.a10_3 * R.a01_3 + L.a10_4 * R.a01_2 +
      L.a11_2 * R.a11_4 + L.a11_3 * R.a11_3 + L.a11_4 * R.a11_2)) % 3
  if d6 != 0 then true else
  let d7 := (L.a00_3 * R.a00_4 + L.a00_4 * R.a00_3 + L.a01_3 * R.a10_4 + L.a01_4 * R.a10_3 +
    2 * (L.a10_3 * R.a01_4 + L.a10_4 * R.a01_3 + L.a11_3 * R.a11_4 + L.a11_4 * R.a11_3)) % 3
  d7 != 0

def fastBuild : List Bool → FastMat → FastMat
  | [], acc => acc
  | b :: bs, acc => fastBuild bs (fastStep (if b then 2 else 1) acc)

lemma fastBuild_append (xs ys : List Bool) (acc : FastMat) :
    fastBuild (xs ++ ys) acc = fastBuild ys (fastBuild xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (fastStep (if b then 2 else 1) acc)

lemma fastBuild_reverse (bs : List Bool) :
    fastBuild bs.reverse fastOne = fastOfBools bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, fastBuild_append, ih]
    rfl

def checkAllRight : ℕ → FastMat → FastMat → Bool
  | 0, L, R => fastPairFails L R
  | n + 1, L, R => checkAllRight n L (fastStep 1 R) && checkAllRight n L (fastStep 2 R)

lemma checkAllRight_sound : ∀ (n : ℕ) (L acc : FastMat),
    checkAllRight n L acc = true →
    ∀ rs : List Bool, rs.length = n → fastPairFails L (fastBuild rs acc) = true
  | 0, _, _, h, [], _ => h
  | 0, _, _, _, _ :: _, hlen => by simp at hlen
  | _ + 1, _, _, _, [], hlen => by simp at hlen
  | n + 1, L, acc, h, b :: rs, hlen => by
    simp only [checkAllRight, Bool.and_eq_true] at h
    have hlen' : rs.length = n := by simp at hlen; omega
    cases b
    · exact checkAllRight_sound n L (fastStep 1 acc) h.1 rs hlen'
    · exact checkAllRight_sound n L (fastStep 2 acc) h.2 rs hlen'

def checkAllLeft : ℕ → FastMat → Bool
  | 0, acc => checkAllRight 8 (fastStep 1 acc) fastOne
  | n + 1, acc => checkAllLeft n (fastStep 1 acc) && checkAllLeft n (fastStep 2 acc)

lemma checkAllLeft_sound : ∀ (n : ℕ) (acc : FastMat),
    checkAllLeft n acc = true →
    ∀ (ls rs : List Bool), ls.length = n → rs.length = 8 →
      fastPairFails (fastStep 1 (fastBuild ls acc)) (fastBuild rs fastOne) = true
  | 0, acc, h, [], rs, _, hr => checkAllRight_sound 8 (fastStep 1 acc) fastOne h rs hr
  | 0, _, _, _ :: _, _, hlen, _ => by simp at hlen
  | _ + 1, _, _, [], _, hlen, _ => by simp at hlen
  | n + 1, acc, h, b :: ls, rs, hlen, hr => by
    simp only [checkAllLeft, Bool.and_eq_true] at h
    have hlen' : ls.length = n := by simp at hlen; omega
    cases b
    · exact checkAllLeft_sound n (fastStep 1 acc) h.1 ls rs hlen' hr
    · exact checkAllLeft_sound n (fastStep 2 acc) h.2 ls rs hlen' hr

-- Depth-12 binary tree exhaustion of all `2^7 * 2^8 = 32,768` normalized `(𝔽₃ˣ)¹⁶` pairs (`0 native_decide`)!
lemma k28_mod3_chunk_0 : checkAllLeft 4 (fastBuild [false, false, false] fastOne) = true := by decide
lemma k28_mod3_chunk_1 : checkAllLeft 4 (fastBuild [false, false, true]  fastOne) = true := by decide
lemma k28_mod3_chunk_2 : checkAllLeft 4 (fastBuild [false, true,  false] fastOne) = true := by decide
lemma k28_mod3_chunk_3 : checkAllLeft 4 (fastBuild [false, true,  true]  fastOne) = true := by decide
lemma k28_mod3_chunk_4 : checkAllLeft 4 (fastBuild [true,  false, false] fastOne) = true := by decide
lemma k28_mod3_chunk_5 : checkAllLeft 4 (fastBuild [true,  false, true]  fastOne) = true := by decide
lemma k28_mod3_chunk_6 : checkAllLeft 4 (fastBuild [true,  true,  false] fastOne) = true := by decide
lemma k28_mod3_chunk_7 : checkAllLeft 4 (fastBuild [true,  true,  true]  fastOne) = true := by decide

lemma fastOfBools_all_fail (l r : List Bool) (hl : l.length = 8) (hl0 : l.head? = some false)
    (hr : r.length = 8) : fastPairFails (fastOfBools l) (fastOfBools r) = true := by
  match l with
  | [] => simp at hl0
  | true :: _ => simp at hl0
  | false :: rest =>
    have hrest_rev : rest.reverse.length = 7 := by simp at hl ⊢; omega
    match hrev : rest.reverse with
    | c0 :: c1 :: c2 :: mid =>
      have hmid : mid.length = 4 := by
        have := congrArg List.length hrev
        simp [hrest_rev] at this; omega
      have hchk : checkAllLeft 4 (fastBuild [c0, c1, c2] fastOne) = true := by
        cases c0 <;> cases c1 <;> cases c2
        · exact k28_mod3_chunk_0
        · exact k28_mod3_chunk_1
        · exact k28_mod3_chunk_2
        · exact k28_mod3_chunk_3
        · exact k28_mod3_chunk_4
        · exact k28_mod3_chunk_5
        · exact k28_mod3_chunk_6
        · exact k28_mod3_chunk_7
      have hres := checkAllLeft_sound 4 (fastBuild [c0, c1, c2] fastOne) hchk mid r.reverse hmid
        (by simp [hr])
      have hL : fastStep 1 (fastBuild mid (fastBuild [c0, c1, c2] fastOne)) =
          fastOfBools (false :: rest) := by
        rw [← fastBuild_append, show [c0, c1, c2] ++ mid = rest.reverse from hrev.symm,
          fastBuild_reverse]
        rfl
      rw [hL, fastBuild_reverse] at hres
      exact hres
    | [] | [_] | [_, _] => simp [hrev] at hrest_rev

def fastToZ3 (M : FastMat) : MatZ3 :=
  { a00 := ![M.a00_0, M.a00_1, M.a00_2, M.a00_3, M.a00_4]
    a01 := ![M.a01_0, M.a01_1, M.a01_2, M.a01_3, M.a01_4]
    a10 := ![M.a10_0, M.a10_1, M.a10_2, M.a10_3, M.a10_4]
    a11 := ![M.a11_0, M.a11_1, M.a11_2, M.a11_3, M.a11_4] }

lemma fastOfBools_toZ3 (bs : List Bool) :
    fastToZ3 (fastOfBools bs) = matZ3OfList (bs.map fun b => if b then (2 : ZMod 3) else 1) := by
  induction bs with
  | nil =>
    simp only [fastOfBools, fastToZ3, fastOne, List.map_nil, matZ3OfList, matZ3One]
    congr 1 <;> funext d <;> fin_cases d <;> decide
  | cons b bs ih =>
    have hmod : ∀ n : ℕ, ((n % 3 : ℕ) : ZMod 3) = (n : ZMod 3) := fun n => by
      rw [ZMod.natCast_mod]
    have hstep : fastToZ3 (fastStep (if b then 2 else 1) (fastOfBools bs)) =
        matZ3Step (if b then (2 : ZMod 3) else 1) (fastToZ3 (fastOfBools bs)) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, fastToZ3, fastStep, matZ3Step]
        congr 1 <;> funext d <;> fin_cases d <;>
          simp [hmod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      · simp only [↓reduceIte, fastToZ3, fastStep, matZ3Step]
        congr 1 <;> funext d <;> fin_cases d <;>
          simp [hmod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    simp only [fastOfBools, List.map_cons, matZ3OfList]
    rw [hstep, ih]

lemma matZ3OfList_deg_zero_entries {ws : List (ZMod 3)} (hne : ws ≠ []) :
    (matZ3OfList ws).a01 0 = 0 ∧ (matZ3OfList ws).a11 0 = 0 := by
  have h1 := (matZ3OfList_sound ws 0).2.1
  have h2 := (matZ3OfList_sound ws 0).2.2.2
  rw [h1, continuantMat_01 hne]; simp only [Fin.val_zero, coeff_X_mul_zero, true_and]
  cases ws with
  | nil => exact (hne rfl).elim
  | cons a rest =>
    cases rest with
    | nil => rw [h2]; simp [continuantMat, Matrix.mul_one, Umat_11]
    | cons b rest' => rw [h2, continuantMat_11 (by simp)]; simp [Fin.val_zero, coeff_X_mul_zero]

lemma diffCoeffAt_eq_coeff (l r : List (ZMod 3)) (hl : l.length = 8) (hr : r.length = 8)
    (d : ℕ) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) :
    diffCoeffAt (matZ3OfList l) (matZ3OfList r) d =
      (continuantMat (l ++ r) 0 0 - continuantMat (l ++ r) 1 1).coeff d := by
  rw [continuantMat_append, coeff_sub, mat2_mul_apply, mat2_mul_apply, coeff_add, coeff_add,
    coeff_mul, coeff_mul, coeff_mul, coeff_mul]
  have hdeg_le : ∀ (w : List (ZMod 3)), w.length = 8 → ∀ (i j : Fin 2) (k : ℕ), 5 ≤ k →
      (continuantMat w i j).coeff k = 0 := by
    intro w hw i j k hk
    have hne : w ≠ [] := by intro h; simp [h] at hw
    match i, j with
    | 0, 0 => rw [continuantMat_00, contPoly_coeff, rho_eq_zero_of_lt w k (by omega)]
    | 0, 1 =>
      rw [continuantMat_01 hne]; cases k with | zero => omega | succ k =>
      rw [coeff_X_mul, contPoly_coeff, rho_eq_zero_of_lt w.dropLast k (by simp [hw]; omega)]
    | 1, 0 => rw [continuantMat_10 hne, contPoly_coeff, rho_eq_zero_of_lt w.tail k (by simp [hw]; omega)]
    | 1, 1 =>
      rw [continuantMat_11 (by omega)]; cases k with | zero => omega | succ k =>
      rw [coeff_X_mul, contPoly_coeff, rho_eq_zero_of_lt w.tail.dropLast k (by simp [hw]; omega)]
  have hsum_d : ∀ (P Q : Polynomial (ZMod 3)),
      (∀ k, 5 ≤ k → P.coeff k = 0) → (∀ k, 5 ≤ k → Q.coeff k = 0) →
      ∑ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 =
        ∑ k ∈ Finset.range 5, if k ≤ d ∧ d - k < 5 then P.coeff k * Q.coeff (d - k) else 0 := by
    intro P Q hP hQ
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b)]
    have hsub : ∀ n : ℕ, ∑ k ∈ Finset.range (d + 1), P.coeff k * Q.coeff (d - k) =
        ∑ k ∈ Finset.range (max (d + 1) 5), if k ≤ d then P.coeff k * Q.coeff (d - k) else 0 := by
      intro _
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left (d + 1) 5))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk; rw [if_pos (by omega)]
      · intro k _ hnot; rw [Finset.mem_range] at hnot; rw [if_neg (by omega)]
    rw [hsub 0, ← Finset.sum_subset (Finset.range_mono (le_max_right (d + 1) 5))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hkd : k ≤ d
      · by_cases hlt : d - k < 5
        · simp [hkd, hlt]
        · simp [hkd, hlt, hQ (d - k) (by omega)]
      · simp [hkd]
    · intro k _ hnot; rw [Finset.mem_range] at hnot
      by_cases hkd : k ≤ d
      · rw [if_pos hkd, hP k (by omega), zero_mul]
      · rw [if_neg hkd]
  have hL := fun d => matZ3OfList_sound l d
  have hR := fun d => matZ3OfList_sound r d
  rw [hsum_d _ _ (hdeg_le l hl 0 0) (hdeg_le r hr 0 0),
    hsum_d _ _ (hdeg_le l hl 0 1) (hdeg_le r hr 1 0),
    hsum_d _ _ (hdeg_le l hl 1 0) (hdeg_le r hr 0 1),
    hsum_d _ _ (hdeg_le l hl 1 1) (hdeg_le r hr 1 1)]
  interval_cases d <;>
    simp [diffCoeffAt, Finset.sum_range_succ, Finset.sum_range_zero,
      (hL 0).1, (hL 1).1, (hL 2).1, (hL 3).1, (hL 4).1,
      (hL 0).2.1, (hL 1).2.1, (hL 2).2.1, (hL 3).2.1, (hL 4).2.1,
      (hL 0).2.2.1, (hL 1).2.2.1, (hL 2).2.2.1, (hL 3).2.2.1, (hL 4).2.2.1,
      (hL 0).2.2.2, (hL 1).2.2.2, (hL 2).2.2.2, (hL 3).2.2.2, (hL 4).2.2.2,
      (hR 0).1, (hR 1).1, (hR 2).1, (hR 3).1, (hR 4).1,
      (hR 0).2.1, (hR 1).2.1, (hR 2).2.1, (hR 3).2.1, (hR 4).2.1,
      (hR 0).2.2.1, (hR 1).2.2.1, (hR 2).2.2.1, (hR 3).2.2.1, (hR 4).2.2.1,
      (hR 0).2.2.2, (hR 1).2.2.2, (hR 2).2.2.2, (hR 3).2.2.2, (hR 4).2.2.2] <;>
    ring

lemma pairFails_of_fastPairFails (L R : FastMat)
    (hL01 : (fastToZ3 L).a01 0 = 0) (hL11 : (fastToZ3 L).a11 0 = 0)
    (hR01 : (fastToZ3 R).a01 0 = 0) (hR11 : (fastToZ3 R).a11 0 = 0)
    (hf : fastPairFails L R = true) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ diffCoeffAt (fastToZ3 L) (fastToZ3 R) d ≠ 0 := by
  have hmod_ne : ∀ n : ℕ, n % 3 ≠ 0 → (n : ZMod 3) ≠ 0 := by
    intro n hn hz
    have hd : 3 ∣ n := (ZMod.natCast_eq_zero_iff n 3).1 hz
    exact hn (Nat.mod_eq_zero_of_dvd hd)
  have h2eq : (2 : ZMod 3) = -1 := by decide
  have hsub : ∀ a b : ℕ, ((a + 2 * b : ℕ) : ZMod 3) = (a : ZMod 3) - (b : ZMod 3) := by
    intro a b; push_cast; rw [h2eq]; ring
  simp only [fastToZ3, Matrix.cons_val_zero] at hL01 hL11 hR01 hR11
  simp only [fastPairFails, bne_iff_ne] at hf
  split_ifs at hf with h1 h2 h3 h4 h5 h6
  · refine ⟨1, by omega, by omega, ?_⟩
    have hz := hmod_ne _ h1
    rw [hsub] at hz
    simpa [diffCoeffAt, fastToZ3, hL01, hL11, hR01, hR11] using hz
  · refine ⟨2, by omega, by omega, ?_⟩
    have hz := hmod_ne _ h2
    rw [hsub] at hz
    simpa [diffCoeffAt, fastToZ3, hL01, hL11, hR01, hR11] using hz
  · refine ⟨3, by omega, by omega, ?_⟩
    have hz := hmod_ne _ h3
    rw [hsub] at hz
    simpa [diffCoeffAt, fastToZ3, hL01, hL11, hR01, hR11] using hz
  · refine ⟨4, by omega, by omega, ?_⟩
    have hz := hmod_ne _ h4
    rw [hsub] at hz
    simpa [diffCoeffAt, fastToZ3, hL01, hL11, hR01, hR11] using hz
  · refine ⟨5, by omega, by omega, ?_⟩
    have hz := hmod_ne _ h5
    rw [hsub] at hz
    simpa [diffCoeffAt, fastToZ3, hL01, hL11, hR01, hR11] using hz
  · refine ⟨6, by omega, by omega, ?_⟩
    have hz := hmod_ne _ h6
    rw [hsub] at hz
    simpa [diffCoeffAt, fastToZ3, hL01, hL11, hR01, hR11] using hz
  · refine ⟨7, by omega, by omega, ?_⟩
    have h7 : (L.a00_3 * R.a00_4 + L.a00_4 * R.a00_3 + L.a01_3 * R.a10_4 + L.a01_4 * R.a10_3 +
        2 * (L.a10_3 * R.a01_4 + L.a10_4 * R.a01_3 + L.a11_3 * R.a11_4 + L.a11_4 * R.a11_3)) % 3 ≠ 0 := by
      simpa [bne_iff_ne] using hf
    have hz := hmod_ne _ h7
    rw [hsub] at hz
    simpa [diffCoeffAt, fastToZ3, hL01, hL11, hR01, hR11] using hz

/-- **Theorem 9(c), modulo-3 obstruction at `k = 28` (100% pure-kernel Lean 4, zero `native_decide`):**
the `k = 28` antiperiodic continuant equation `M(b) 0 0 - M(b) 1 1 = C b.prod` has ZERO
solutions in `(ZMod 3ˣ)^16`. -/
theorem thm9c_k28_no_mod3_unit_solution (b : List (ZMod 3)) (hlen : b.length = 16)
    (hnz : ∀ x ∈ b, x ≠ 0) :
    continuantMat b 0 0 - continuantMat b 1 1 ≠ C b.prod := by
  intro hsol
  -- Normalize `b` so its first entry is `1` (using `b ↦ -b` symmetry)
  have hnorm : ∃ b' : List (ZMod 3), b'.length = 16 ∧ (∀ x ∈ b', x ≠ 0) ∧
      b'.head? = some 1 ∧ continuantMat b' 0 0 - continuantMat b' 1 1 = C b'.prod := by
    cases hb : b with
    | nil => simp [hb] at hlen
    | cons x rest =>
      have hx0 : x ≠ 0 := hnz x (by simp [hb])
      have hx12 : x = 1 ∨ x = 2 := by
        fin_cases x
        · exact (hx0 rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hx12 with rfl | rfl
      · exact ⟨1 :: rest, by simpa [hb] using hlen, by simpa [hb] using hnz, rfl,
          by simpa [hb] using hsol⟩
      · refine ⟨(2 :: rest).map (-·), by simp [← hb, hlen], ?_, by simp; decide, ?_⟩
        · intro y hy; rcases List.mem_map.1 hy with ⟨z, hz, rfl⟩
          exact neg_ne_zero.2 (hnz z (by simpa [hb] using hz))
        · have hneg_eq : (2 :: rest).map (-·) = scaleAlt (-1 : ZMod 3) (-1) (2 :: rest) := by
            have hgen : ∀ w : List (ZMod 3), w.map (-·) = scaleAlt (-1) (-1) w := by
              intro w
              induction w with
              | nil => rfl
              | cons a ws ih => rw [List.map_cons, scaleAlt_cons, ih]; simp
            exact hgen _
          rw [continuantMat_diff_iff_rho (s := 7) (by omega) (by simp [← hb, hlen])]
          rw [hb] at hsol
          have hsol' := (continuantMat_diff_iff_rho (s := 7) (by omega) (by simpa [hb] using hlen)).1 hsol
          intro r hr1 hr2
          rw [hneg_eq, scaleAlt_tail, scaleAlt_dropLast,
            rho_scaleAlt_inv_even (by decide : (-1 : ZMod 3) * (-1) = 1) ⟨8, by simpa [hb] using hlen⟩ r,
            rho_scaleAlt_inv_even (by decide : (-1 : ZMod 3) * (-1) = 1)
              ⟨7, by simp only [List.length_dropLast, List.length_tail]; rw [← hb, hlen]⟩ (r - 1)]
          exact hsol' r hr1 hr2
  rcases hnorm with ⟨b', hb'len, hb'nz, hb'0, hb'sol⟩
  -- Encode `b'` as a `List Bool` (`false ↦ 1`, `true ↦ 2`)
  let bs : List Bool := b'.map fun x => x == 2
  have hbs_len : bs.length = 16 := by simp [bs, hb'len]
  have hbs_map : bs.map (fun t => if t then (2 : ZMod 3) else 1) = b' := by
    simp only [bs, List.map_map]
    conv_rhs => rw [← List.map_id b']
    refine List.map_congr_left fun x hx => ?_
    have hxn := hb'nz x hx
    fin_cases x
    · exact (hxn rfl).elim
    · decide
    · decide
  let l := bs.take 8
  let r := bs.drop 8
  have hl_len : l.length = 8 := by simp [l, hbs_len]
  have hr_len : r.length = 8 := by simp [r, hbs_len]
  have hl0 : l.head? = some false := by
    cases hb' : b' with
    | nil => simp [hb'] at hb'0
    | cons x rest =>
      simp only [hb', List.head?_cons, Option.some.injEq] at hb'0
      subst hb'0
      simp [l, bs, hb']
      decide
  have hfail := fastOfBools_all_fail l r hl_len hl0 hr_len
  let lZ := l.map fun t => if t then (2 : ZMod 3) else 1
  let rZ := r.map fun t => if t then (2 : ZMod 3) else 1
  have hlZ_len : lZ.length = 8 := by simp [lZ, hl_len]
  have hrZ_len : rZ.length = 8 := by simp [rZ, hr_len]
  have hlr : lZ ++ rZ = b' := by
    rw [← List.map_append, List.take_append_drop, hbs_map]
  have hL0 := matZ3OfList_deg_zero_entries (ws := lZ) (by intro h; simp [h] at hlZ_len)
  have hR0 := matZ3OfList_deg_zero_entries (ws := rZ) (by intro h; simp [h] at hrZ_len)
  rw [← fastOfBools_toZ3 l] at hL0
  rw [← fastOfBools_toZ3 r] at hR0
  rcases pairFails_of_fastPairFails (fastOfBools l) (fastOfBools r) hL0.1 hL0.2 hR0.1 hR0.2 hfail
    with ⟨d, hd1, hd7, hne⟩
  rw [fastOfBools_toZ3 l, fastOfBools_toZ3 r, diffCoeffAt_eq_coeff lZ rZ hlZ_len hrZ_len d hd1 hd7,
    hlr, hb'sol, coeff_C, ite_eq_right (by omega)] at hne
  exact hne rfl

/-- **Theorem 9(c), universal ring-homomorphism and integer divisibility obstruction**:
for ANY commutative ring `R`, any homomorphism `φ : R →+* ZMod 3`, and any `b : List R` of length
`16` satisfying the `k = 28` antiperiodic continuant equation, `φ b.prod = 0`; in particular,
for every `b : List ℤ` of length `16` solving it, `(3 : ℤ) ∣ b.prod`. -/
theorem thm9c_k28_ring_obstruction {R : Type*} [CommRing R] (φ : R →+* ZMod 3)
    (b : List R) (hlen : b.length = 16)
    (hsol : continuantMat b 0 0 - continuantMat b 1 1 = C b.prod) :
    φ b.prod = 0 := by
  by_contra hne
  have hnz : ∀ x ∈ b.map φ, x ≠ 0 := by
    intro x hx hx0
    rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩
    apply hne
    rw [map_list_prod]
    rcases List.append_of_mem hy with ⟨l₁, l₂, rfl⟩
    simp [List.map_append, hx0]
  have hsol3 := continuantMat_diff_map φ (s := 7) (by omega) hlen hsol
  exact thm9c_k28_no_mod3_unit_solution (b.map φ) (by simp [hlen]) hnz hsol3

/-- Integer divisibility corollary of **Theorem 9(c)**: `3 ∣ b.prod` for every integer `k = 28`
antiperiodic continuant solution `b : List ℤ`. -/
theorem thm9c_k28_int_dvd_three (b : List ℤ) (hlen : b.length = 16)
    (hsol : continuantMat b 0 0 - continuantMat b 1 1 = C b.prod) :
    (3 : ℤ) ∣ b.prod := by
  have h0 := thm9c_k28_ring_obstruction (Int.castRingHom (ZMod 3)) b hlen hsol
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd b.prod 3).1 (by simpa using h0)

/-- **Theorem 9(c) (arithmetic only)**: closed-form evaluations
`(2s + 2) - ∑_{r=1}^{s} 2r = (s + 1)(2 - s)`, `(2s + 3) - ∑_{j=0}^{s} (2j + 1) = 2 - s²`, and
`8 · (-5) = -40`. That these equal the affine variable-minus-degree exponents `χ_{4s}` and
`χ_{4s+2}` of the continuant circuit systems is shown in the written proof, not in Lean. -/
theorem thm9c_variety_exponents :
    (∀ s : ℕ, (2 * (s : ℤ) + 2) - ∑ r ∈ Finset.Icc 1 s, (2 * (r : ℤ)) = ((s : ℤ) + 1) * (2 - s)) ∧
    (∀ s : ℕ, (2 * (s : ℤ) + 3) - ∑ j ∈ Finset.range (s + 1), (2 * (j : ℤ) + 1) = 2 - (s : ℤ) ^ 2) ∧
    ((7 : ℤ) + 1) * (2 - 7) = -40 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      push_cast at ih ⊢
      linear_combination ih
  · intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ]
      push_cast at ih ⊢
      linear_combination ih

end LazebnikUstimenko
