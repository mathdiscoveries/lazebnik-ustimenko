/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LazebnikUstimenko.CascadeAndDk3
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Euler Continuants, Twisted Half-Turn Law (Theorem 7), and Prime-Preserving Lift (Proposition 10)

This module develops the algebraic continuant-matrix framework for zero-edge walks in the
Lazebnik–Ustimenko graphs `D(k, R)` over arbitrary commutative rings and integral domains `R`:

1. **Euler continuant polynomials `rho r w` and the `2 × 2` transfer matrix `continuantMat w`**
   (Lemma 2.4 of the companion paper), with right/left endpoint recurrences, bidegree scaling,
   and determinant `(-X) ^ w.length`.
2. **Exact walk-to-continuant correspondence** (XCT 2023 Lemma 1, Lemma 2, Theorem 1):
   `walkPairInf` evaluates any zero-edge walk in `D(k, R)` coordinate-by-coordinate in terms of
   `rhoZ`, yielding `ZeroEdgeCircuit (4 * s + 1) ω ↔ ZeroEdgeCircuit (4 * s + 2) ω` for all `s ≥ 1`.
3. **Theorem 7(a) (Twisted half-turn law and continuant criterion)**: over any integral domain `R`,
   for `s ≥ 1` and `n = 2 * s + 3`, a nonzero tuple `ω` of length `2 * n` is a zero-edge circuit
   of `D(4 * s + 1, R)` (equivalently `D(4 * s + 2, R)`) if and only if it obeys the twisted
   half-turn symmetry `ω_{j+n} = λ^{(-1)^j} ω_j` (`λ = A / B`) together with the `2 × 2` continuant
   matrix equation `A * M(g) 0 0 + B * M(g) 1 1 = C (A * g.prod)`. Also proves the rescaling to a
   strictly periodic circuit `(g̃, g̃)` and the `s = 0` (`k = 2`) boundary case.
4. **Interleaving lift matrix conjugation identity** (XCT 2023 Lemmas 3–4, Theorem 2(4)):
   `Q * U(a) * U(1) * U(b) * U(-1) * Q⁻¹ = - U(a)|_{-X²} * U(b)|_{-X²}`, yielding:
   * `zeroEdgeCircuit_interleavePos_4s_plus_3` (`D(2s, R) → D(4s + 3, R)`),
   * `zeroEdgeCircuit_interleavePos_char2_8w_plus_4` (`D(4w, R) → D(8w + 4, R)` in char 2),
   * **Proposition 10** (`prop_8w_lift`): unconditional `α = -1` prime-preserving interleaving lift
     from any periodic `(4w + 2)`-circuit `(g, g)` of `D(4w - 2, R)` to an `(8w + 4)`-circuit in
     `D(8w - 1, R)` and `D(8w, R)` whose entries lie in `{±1} ∪ {±g_j}`.
5. **Theorem 7(b) (Doubly-infinite characteristic-2 families and dyadic cascades)**:
   pure-kernel Frobenius Cayley–Hamilton proof for both `g^(a,b)(c)` and `g_iter^(a,b)(c)` over
   any ring of characteristic 2, yielding exact girths for all `q = 2^m ≥ 4` (and all infinite
   fields of char 2) at all `a, b ≥ 1` with `a + b ≥ 3` and all dyadic cascade levels `t ≥ 1`.
6. **Antiperiodic continuant criterion** (`zeroEdgeCircuit_antiperiodic`): sufficiency of
   `M(b) 0 0 - M(b) 1 1 = C b.prod` for `D(4s - 1, R)` and `D(4s, R)` (`s ≥ 1`).
-/

@[expose] public section

namespace LazebnikUstimenko

open Polynomial

/-! ### Part 1: Euler Continuants `rho`, `rhoZ`, `contPoly`, and `continuantMat` -/

/-- Euler continuant polynomial `rho r w`: sum of products after deleting `r` disjoint adjacent
pairs from `w`. -/
def rho {R : Type*} [CommRing R] : ℕ → List R → R
  | 0, [] => 1
  | _ + 1, [] => 0
  | 0, [a] => a
  | _ + 1, [_a] => 0
  | 0, a :: b :: ws => a * rho 0 (b :: ws)
  | r + 1, a :: b :: ws => a * rho (r + 1) (b :: ws) + rho r ws

/-- Integer-indexed Euler continuant polynomial (`0` for `r < 0`). -/
def rhoZ {R : Type*} [CommRing R] (r : ℤ) (w : List R) : R :=
  if r < 0 then 0 else rho r.toNat w

/-- Generating polynomial `∑_r (rho r w) * X^r` in `R[X]`. -/
noncomputable def contPoly {R : Type*} [CommRing R] : List R → Polynomial R
  | [] => 1
  | [a] => Polynomial.C a
  | a :: b :: ws => Polynomial.C a * contPoly (b :: ws) + Polynomial.X * contPoly ws

/-- Step `2 × 2` continuant transfer matrix `[[C a, X], [1, 0]]` over `R[X]`. -/
noncomputable def Umat {R : Type*} [CommRing R] (a : R) :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => Polynomial.C a
    | 0, 1 => Polynomial.X
    | 1, 0 => 1
    | _, _ => 0

/-- `2 × 2` continuant transfer matrix product `M(w; X) = ∏_{a ∈ w} Umat a`. -/
noncomputable def continuantMat {R : Type*} [CommRing R] :
    List R → Matrix (Fin 2) (Fin 2) (Polynomial R)
  | [] => 1
  | a :: ws => Umat a * continuantMat ws

/-- Alternating bidegree rescaling `scaleAlt a b [x₀, x₁, x₂, x₃, ...] = [a*x₀, b*x₁, a*x₂, ...]`. -/
def scaleAlt {R : Type*} [CommRing R] (a b : R) : List R → List R
  | [] => []
  | [x] => [a * x]
  | x :: y :: rest => (a * x) :: (b * y) :: scaleAlt a b rest

lemma mat2_mul_apply {α : Type*} [Semiring α] (A B : Matrix (Fin 2) (Fin 2) α) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma Umat_00 {R : Type*} [CommRing R] (a : R) : Umat a 0 0 = C a := rfl
lemma Umat_01 {R : Type*} [CommRing R] (a : R) : Umat a 0 1 = X := rfl
lemma Umat_10 {R : Type*} [CommRing R] (a : R) : Umat a 1 0 = 1 := rfl
lemma Umat_11 {R : Type*} [CommRing R] (a : R) : Umat a 1 1 = 0 := rfl

lemma rho_zero {R : Type*} [CommRing R] : ∀ w : List R, rho 0 w = w.prod
  | [] => rfl
  | [a] => by simp [rho]
  | a :: b :: ws => by simp [rho, rho_zero (b :: ws)]

lemma rho_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ (r : ℕ) (w : List R), rho r (w.map f) = f (rho r w)
  | 0, [] => by simp [rho]
  | _ + 1, [] => by simp [rho]
  | 0, [a] => by simp [rho]
  | _ + 1, [a] => by simp [rho]
  | 0, a :: b :: ws => by
    simp only [List.map_cons, rho, map_mul]
    rw [← List.map_cons, rho_map f 0 (b :: ws)]
  | r + 1, a :: b :: ws => by
    simp only [List.map_cons, rho, map_add, map_mul]
    rw [← List.map_cons, rho_map f (r + 1) (b :: ws), rho_map f r ws]

lemma rho_eq_zero_of_lt {R : Type*} [CommRing R] :
    ∀ (w : List R) (r : ℕ), w.length < 2 * r → rho r w = 0
  | [], 0, h => by omega
  | [], _ + 1, _ => rfl
  | [_], 0, h => by omega
  | [_], _ + 1, _ => rfl
  | _ :: _ :: _, 0, h => by omega
  | a :: b :: ws, r + 1, h => by
    simp only [List.length_cons] at h
    simp only [rho]
    rw [rho_eq_zero_of_lt (b :: ws) (r + 1) (by simp; omega),
      rho_eq_zero_of_lt ws r (by omega)]
    ring

lemma rho_half_even {R : Type*} [CommRing R] :
    ∀ (w : List R) (m : ℕ), w.length = 2 * m → rho m w = 1
  | [], 0, _ => rfl
  | [], m + 1, h => by simp at h
  | [_], m, h => by simp at h; omega
  | a :: b :: ws, 0, h => by simp at h
  | a :: b :: ws, m + 1, h => by
    simp only [List.length_cons] at h
    simp only [rho]
    rw [rho_eq_zero_of_lt (b :: ws) (m + 1) (by simp; omega),
      rho_half_even ws m (by omega)]
    ring

lemma contPoly_coeff {R : Type*} [CommRing R] :
    ∀ (w : List R) (r : ℕ), (contPoly w).coeff r = rho r w
  | [], 0 => by simp [contPoly, rho]
  | [], r + 1 => by simp [contPoly, rho, coeff_one]
  | [a], 0 => by simp [contPoly, rho]
  | [a], r + 1 => by simp [contPoly, rho]
  | a :: b :: ws, 0 => by
    simp only [contPoly, coeff_add, coeff_C_mul, coeff_X_mul_zero, add_zero, rho]
    exact congrArg (a * ·) (contPoly_coeff (b :: ws) 0)
  | a :: b :: ws, r + 1 => by
    simp only [contPoly, coeff_add, coeff_C_mul, coeff_X_mul, rho]
    rw [contPoly_coeff (b :: ws) (r + 1), contPoly_coeff ws r]

lemma contPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (w : List R) :
    contPoly (w.map f) = (contPoly w).map f := by
  ext r
  rw [contPoly_coeff, coeff_map, contPoly_coeff, rho_map]

lemma continuantMat_append {R : Type*} [CommRing R] (w₁ w₂ : List R) :
    continuantMat (w₁ ++ w₂) = continuantMat w₁ * continuantMat w₂ := by
  induction w₁ with
  | nil => simp [continuantMat]
  | cons a ws ih => simp [continuantMat, ih, Matrix.mul_assoc]

lemma Umat_det {R : Type*} [CommRing R] (a : R) : (Umat a).det = -X := by
  rw [Matrix.det_fin_two]
  simp [Umat_00, Umat_01, Umat_10, Umat_11]

lemma continuantMat_det {R : Type*} [CommRing R] (w : List R) :
    (continuantMat w).det = (-X) ^ w.length := by
  induction w with
  | nil => simp [continuantMat]
  | cons a ws ih =>
    simp only [continuantMat, Matrix.det_mul, Umat_det, ih, List.length_cons, pow_succ']

/-- Lemma 2.4 (`lem:continuant-matrix`): the four entries of `continuantMat w`. -/
lemma continuantMat_entries {R : Type*} [CommRing R] :
    ∀ w : List R,
      continuantMat w 0 0 = contPoly w ∧
      (w ≠ [] → continuantMat w 0 1 = X * contPoly w.dropLast) ∧
      (w ≠ [] → continuantMat w 1 0 = contPoly w.tail) ∧
      (2 ≤ w.length → continuantMat w 1 1 = X * contPoly w.tail.dropLast)
  | [] => by
    refine ⟨by simp [continuantMat, contPoly], fun h => (h rfl).elim,
      fun h => (h rfl).elim, fun h => by simp at h⟩
  | [a] => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [continuantMat, Umat_00, contPoly]
    · intro _; simp [continuantMat, Umat_01, contPoly]
    · intro _; simp [continuantMat, Umat_10, contPoly]
    · intro h; simp at h
  | [a, b] => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [continuantMat, mat2_mul_apply, Umat_00, Umat_01, Umat_10, contPoly]
    · intro _
      simp [continuantMat, mat2_mul_apply, Umat_00, Umat_01, Umat_11, contPoly]
    · intro _
      simp [continuantMat, mat2_mul_apply, Umat_00, Umat_10, Umat_11, contPoly]
    · intro _
      simp [continuantMat, mat2_mul_apply, Umat_01, Umat_10, Umat_11, contPoly]
  | a :: b :: c :: ws => by
    have ih := continuantMat_entries (b :: c :: ws)
    rcases ih with ⟨h00, h01, h10, h11⟩
    have hne : b :: c :: ws ≠ [] := List.cons_ne_nil _ _
    have hlen : 2 ≤ (b :: c :: ws).length := by simp
    have h01' := h01 hne
    have h10' := h10 hne
    have h11' := h11 hlen
    have hstep : continuantMat (a :: b :: c :: ws) = Umat a * continuantMat (b :: c :: ws) := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep, mat2_mul_apply, Umat_00, Umat_01, h00, h10']
      rfl
    · intro _
      rw [hstep, mat2_mul_apply, Umat_00, Umat_01, h01', h11']
      have hdl1 : (a :: b :: c :: ws).dropLast = a :: b :: (c :: ws).dropLast := rfl
      have hdl2 : (b :: c :: ws).dropLast = b :: (c :: ws).dropLast := rfl
      have hdl3 : (b :: c :: ws).tail.dropLast = (c :: ws).dropLast := rfl
      rw [hdl1, hdl2, hdl3]
      simp only [contPoly]
      ring
    · intro _
      rw [hstep, mat2_mul_apply, Umat_10, Umat_11, one_mul, zero_mul, add_zero]
      exact h00
    · intro _
      rw [hstep, mat2_mul_apply, Umat_10, Umat_11, one_mul, zero_mul, add_zero]
      exact h01'

lemma continuantMat_00 {R : Type*} [CommRing R] (w : List R) :
    continuantMat w 0 0 = contPoly w := (continuantMat_entries w).1

lemma continuantMat_01 {R : Type*} [CommRing R] {w : List R} (hw : w ≠ []) :
    continuantMat w 0 1 = X * contPoly w.dropLast := (continuantMat_entries w).2.1 hw

lemma continuantMat_10 {R : Type*} [CommRing R] {w : List R} (hw : w ≠ []) :
    continuantMat w 1 0 = contPoly w.tail := (continuantMat_entries w).2.2.1 hw

lemma continuantMat_11 {R : Type*} [CommRing R] {w : List R} (hw : 2 ≤ w.length) :
    continuantMat w 1 1 = X * contPoly w.tail.dropLast := (continuantMat_entries w).2.2.2 hw

/-- Right-endpoint recurrence for `contPoly`:
`contPoly (w ++ [z]) = C z * contPoly w + X * contPoly w.dropLast` for `w ≠ []`. -/
lemma contPoly_append_singleton {R : Type*} [CommRing R] {w : List R} (hw : w ≠ []) (z : R) :
    contPoly (w ++ [z]) = C z * contPoly w + X * contPoly w.dropLast := by
  have h := continuantMat_append w [z]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial R) => M 0 0) h
  simp only [continuantMat_00, mat2_mul_apply, continuantMat, Umat_00, Umat_10, mul_one] at h00
  rw [continuantMat_01 hw] at h00
  rw [h00]; ring

lemma rho_append_singleton_succ {R : Type*} [CommRing R] {w : List R} (hw : w ≠ []) (z : R)
    (r : ℕ) :
    rho (r + 1) (w ++ [z]) = z * rho (r + 1) w + rho r w.dropLast := by
  have h := congrArg (fun p : Polynomial R => p.coeff (r + 1)) (contPoly_append_singleton hw z)
  simp only [contPoly_coeff, coeff_add, coeff_C_mul, coeff_X_mul] at h
  exact h

lemma rhoZ_append_singleton {R : Type*} [CommRing R] {w : List R} (hw : w ≠ []) (z : R) (r : ℤ) :
    rhoZ r (w ++ [z]) = z * rhoZ r w + rhoZ (r - 1) w.dropLast := by
  by_cases hneg : r < 0
  · have hneg1 : r - 1 < 0 := by omega
    simp [rhoZ, hneg, hneg1]
  · by_cases hzero : r = 0
    · subst hzero
      simp [rhoZ, rho_zero]
      ring
    · have hpos : 0 < r := by omega
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
      have hn1 : ¬ ((k : ℤ) + 1 < 0) := by omega
      have hn2 : ¬ ((k : ℤ) + 1 - 1 < 0) := by omega
      have ht1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
      have ht2 : ((k : ℤ) + 1 - 1).toNat = k := by omega
      simp only [rhoZ, hn1, hn2, ↓reduceIte, ht1, ht2]
      exact rho_append_singleton_succ hw z k

lemma rhoZ_ofNat {R : Type*} [CommRing R] (r : ℕ) (w : List R) :
    rhoZ (r : ℤ) w = rho r w := by
  simp [rhoZ]

lemma rhoZ_neg {R : Type*} [CommRing R] {r : ℤ} (hr : r < 0) (w : List R) :
    rhoZ r w = 0 := by
  simp [rhoZ, hr]

lemma rho_cons_cons {R : Type*} [CommRing R] (a b : R) (ws : List R) (r : ℕ) :
    rho (r + 1) (a :: b :: ws) = a * rho (r + 1) (b :: ws) + rho r ws := rfl

lemma scaleAlt_length {R : Type*} [CommRing R] (a b : R) :
    ∀ w : List R, (scaleAlt a b w).length = w.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by simp [scaleAlt, scaleAlt_length a b rest]

private lemma dropLast_append_one {α : Type*} (l : List α) (a : α) :
    (l ++ [a]).dropLast = l := by
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
  simp

lemma scaleAlt_cons {R : Type*} [CommRing R] (a b x : R) :
    ∀ w : List R, scaleAlt a b (x :: w) = (a * x) :: scaleAlt b a w
  | [] => rfl
  | [_] => rfl
  | y :: z :: rest => by
    simp only [scaleAlt, scaleAlt_cons a b z rest]

lemma scaleAlt_dropLast {R : Type*} [CommRing R] (a b : R) :
    ∀ w : List R, (scaleAlt a b w).dropLast = scaleAlt a b w.dropLast
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | x :: y :: z :: rest => by
    simp only [scaleAlt, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    have hne : scaleAlt a b (z :: rest) ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [scaleAlt_length] at this
      simp at this
    rw [List.dropLast_cons_of_ne_nil hne, scaleAlt_dropLast a b (z :: rest)]

lemma scaleAlt_tail {R : Type*} [CommRing R] (a b : R) :
    ∀ w : List R, (scaleAlt a b w).tail = scaleAlt b a w.tail
  | [] => rfl
  | x :: rest => by rw [scaleAlt_cons]; rfl

lemma scaleAlt_append_even {R : Type*} [CommRing R] (a b : R) :
    ∀ (w₁ w₂ : List R), Even w₁.length →
      scaleAlt a b (w₁ ++ w₂) = scaleAlt a b w₁ ++ scaleAlt a b w₂
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: rest, w₂, h => by
    have he : Even rest.length := by
      rcases h with ⟨m, hm⟩
      simp only [List.length_cons] at hm
      exact ⟨m - 1, by omega⟩
    simp [scaleAlt, scaleAlt_append_even a b rest w₂ he]

lemma scaleAlt_append_odd {R : Type*} [CommRing R] (a b : R) :
    ∀ (w₁ w₂ : List R), Odd w₁.length →
      scaleAlt a b (w₁ ++ w₂) = scaleAlt a b w₁ ++ scaleAlt b a w₂
  | [], _, h => by rcases h with ⟨m, hm⟩; simp at hm
  | [x], w₂, _ => by simp [scaleAlt, scaleAlt_cons]
  | x :: y :: rest, w₂, h => by
    have ho : Odd rest.length := by
      rcases h with ⟨m, hm⟩
      simp only [List.length_cons] at hm
      exact ⟨m - 1, by omega⟩
    simp [scaleAlt, scaleAlt_append_odd a b rest w₂ ho]

/-- Exact bidegree scaling formula for `rho r (scaleAlt a b w)` over any commutative ring `R`. -/
lemma rho_scaleAlt {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (w : List R) (a b : R) (r : ℕ), w.length = n →
      rho r (scaleAlt a b w) =
        if Even n then
          a ^ (n / 2 - r) * b ^ (n / 2 - r) * rho r w
        else
          a ^ (n / 2 + 1 - r) * b ^ (n / 2 - r) * rho r w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w a b r hlen
    match w with
    | [] =>
      subst hlen
      cases r with
      | zero => simp [scaleAlt, rho]
      | succ r => simp [scaleAlt, rho]
    | [x] =>
      subst hlen
      cases r with
      | zero => simp [scaleAlt, rho]
      | succ r => simp [scaleAlt, rho]
    | x :: y :: rest =>
      have hlen1 : (y :: rest).length = n - 1 := by simp only [List.length_cons] at hlen ⊢; omega
      have hlen2 : rest.length = n - 2 := by simp only [List.length_cons] at hlen; omega
      have hn2 : 2 ≤ n := by simp only [List.length_cons] at hlen; omega
      by_cases hlt : n < 2 * r
      · rw [rho_eq_zero_of_lt (scaleAlt a b (x :: y :: rest)) r (by rw [scaleAlt_length, hlen]; exact hlt),
          rho_eq_zero_of_lt (x :: y :: rest) r (by rw [hlen]; exact hlt)]
        split_ifs <;> ring
      · have hle : 2 * r ≤ n := by omega
        cases r with
        | zero =>
          have hrec := ih (n - 1) (by omega) (y :: rest) b a 0 hlen1
          rw [scaleAlt_cons, scaleAlt_cons]
          simp only [rho]
          rw [← scaleAlt_cons b a y rest, hrec]
          by_cases he : Even n
          · have hno : ¬ Even (n - 1) := by rcases he with ⟨m, hm⟩; intro ⟨m', hm'⟩; omega
            simp only [he, hno, ↓reduceIte, Nat.sub_zero]
            rcases he with ⟨m, hm⟩
            have hm1 : n / 2 = m := by omega
            have hm2 : (n - 1) / 2 = m - 1 := by omega
            have hm_pos : 1 ≤ m := by omega
            rw [hm1, hm2, show m - 1 + 1 = m by omega]
            rw [show a ^ m = a * a ^ (m - 1) by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']]
            ring
          · have he1 : Even (n - 1) := by
              rcases Nat.not_even_iff_odd.1 he with ⟨m, hm⟩
              exact ⟨m, by omega⟩
            simp only [he, he1, ↓reduceIte, Nat.sub_zero]
            rcases Nat.not_even_iff_odd.1 he with ⟨m, hm⟩
            have hm1 : (n - 1) / 2 = n / 2 := by omega
            rw [hm1, pow_succ']
            ring
        | succ r =>
          have hrec1 := ih (n - 1) (by omega) (y :: rest) b a (r + 1) hlen1
          have hrec2 := ih (n - 2) (by omega) rest a b r hlen2
          rw [scaleAlt_cons, scaleAlt_cons]
          simp only [rho]
          rw [← scaleAlt_cons b a y rest, hrec1, hrec2]
          by_cases he : Even n
          · have hno1 : ¬ Even (n - 1) := by rcases he with ⟨m, hm⟩; intro ⟨m', hm'⟩; omega
            have he2 : Even (n - 2) := by rcases he with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
            simp only [he, hno1, he2, ↓reduceIte]
            rcases he with ⟨m, hm⟩
            have hm0 : n / 2 = m := by omega
            have hm1 : (n - 1) / 2 = m - 1 := by omega
            have hm2 : (n - 2) / 2 = m - 1 := by omega
            have hr_le : r + 1 ≤ m := by omega
            rw [hm0, hm1, hm2]
            have hsub1 : m - 1 + 1 - (r + 1) = m - (r + 1) := by omega
            have hsub2 : m - 1 - r = m - (r + 1) := by omega
            rw [hsub1, hsub2]
            by_cases hrm : r + 1 = m
            · subst hrm
              have hzero : rho (r + 1) (y :: rest) = 0 :=
                rho_eq_zero_of_lt (y :: rest) (r + 1) (by omega)
              rw [hzero]; simp
            · have hsub3 : m - (r + 1) = (m - 1 - (r + 1)) + 1 := by omega
              rw [show a ^ (m - (r + 1)) = a * a ^ (m - 1 - (r + 1)) by
                conv_lhs => rw [hsub3, pow_succ']]
              ring
          · have he1 : Even (n - 1) := by
              rcases Nat.not_even_iff_odd.1 he with ⟨m, hm⟩; exact ⟨m, by omega⟩
            have hno2 : ¬ Even (n - 2) := by
              rcases Nat.not_even_iff_odd.1 he with ⟨m, hm⟩; intro ⟨m', hm'⟩; omega
            simp only [he, he1, hno2, ↓reduceIte]
            rcases Nat.not_even_iff_odd.1 he with ⟨m, hm⟩
            have hm0 : n / 2 = m := by omega
            have hm1 : (n - 1) / 2 = m := by omega
            have hm2 : (n - 2) / 2 = m - 1 := by omega
            have hm_ge : 1 ≤ m := by omega
            have hr_le : r + 1 ≤ m := by omega
            rw [hm0, hm1, hm2]
            have hsub1 : m - 1 + 1 - r = m + 1 - (r + 1) := by omega
            have hsub2 : m - 1 - r = m - (r + 1) := by omega
            have hsub3 : m + 1 - (r + 1) = (m - (r + 1)) + 1 := by omega
            rw [hsub1, hsub2, show a ^ (m + 1 - (r + 1)) = a * a ^ (m - (r + 1)) by
              conv_lhs => rw [hsub3, pow_succ']]
            ring

lemma rho_scaleAlt_inv_even {R : Type*} [CommRing R] {a b : R} (hab : a * b = 1)
    {w : List R} (hw : Even w.length) (r : ℕ) :
    rho r (scaleAlt a b w) = rho r w := by
  rw [rho_scaleAlt w.length w a b r rfl]
  simp only [hw, ↓reduceIte, ← mul_pow, hab, one_pow, one_mul]

lemma rho_scaleAlt_inv_odd {R : Type*} [CommRing R] {a b : R} (hab : a * b = 1)
    {w : List R} (hw : Odd w.length) (r : ℕ) :
    rho r (scaleAlt a b w) = a * rho r w := by
  by_cases hlt : w.length < 2 * r
  · rw [rho_eq_zero_of_lt _ r (by rw [scaleAlt_length]; exact hlt),
      rho_eq_zero_of_lt _ r hlt, mul_zero]
  · rw [rho_scaleAlt w.length w a b r rfl]
    have hno : ¬ Even w.length := Nat.not_even_iff_odd.2 hw
    simp only [hno, ↓reduceIte]
    have hsub : w.length / 2 + 1 - r = (w.length / 2 - r) + 1 := by
      rcases hw with ⟨m, hm⟩; omega
    rw [hsub, pow_succ', mul_assoc, mul_assoc a, ← mul_assoc (a ^ _), ← mul_pow, hab, one_pow,
      one_mul]

/-! ### Part 2: Zero-Edge Walks in `D(k, R)` and Exact Continuant Coordinates (XCT Lemma 1) -/

/-- Infinite-coordinate line step in `D(∞, R)` over any commutative ring `R`. -/
def stepLineInfR {R : Type*} [CommRing R] (p : ℕ → R) (x : R) : ℕ → R
  | 0 => x
  | 1 => p 0 * x - p 1
  | 2 => p 0 * stepLineInfR p x 1 - p 2
  | j + 3 =>
    if (j + 4) % 4 = 0 ∨ (j + 4) % 4 = 1 then
      p (j + 1) * x - p (j + 3)
    else
      p 0 * stepLineInfR p x (j + 1) - p (j + 3)

/-- Infinite-coordinate point step in `D(∞, R)` over any commutative ring `R`. -/
def stepPointInfR {R : Type*} [CommRing R] (l : ℕ → R) (x : R) : ℕ → R
  | 0 => x
  | 1 => x * l 0 - l 1
  | 2 => x * l 1 - l 2
  | j + 3 =>
    if (j + 4) % 4 = 0 ∨ (j + 4) % 4 = 1 then
      stepPointInfR l x (j + 1) * l 0 - l (j + 3)
    else
      x * l (j + 1) - l (j + 3)

lemma stepLineInfR_eq_stepLine {k : ℕ} {R : Type*} [CommRing R] (p : ℕ → R) (x : R) :
    ∀ (j : ℕ) (hj : j < k),
      stepLineInfR p x j = stepLine (fun i : Fin k => p i.val) x ⟨j, hj⟩ := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      simp only [stepLineInfR, stepLine, stepLineCoord]
    | j + 3 =>
      simp only [stepLineInfR, stepLine, stepLineCoord]
      rw [show j + 3 + 1 = j + 4 by omega]
      by_cases hc : (j + 4) % 4 = 0 ∨ (j + 4) % 4 = 1
      · simp only [hc, ite_true]
      · simp only [hc, ite_false]
        rw [ih (j + 1) (by omega) (by omega)]
        rfl

lemma stepPointInfR_eq_stepPoint {k : ℕ} {R : Type*} [CommRing R] (l : ℕ → R) (x : R) :
    ∀ (j : ℕ) (hj : j < k),
      stepPointInfR l x j = stepPoint (fun i : Fin k => l i.val) x ⟨j, hj⟩ := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | j + 3 =>
      simp only [stepPointInfR, stepPoint, stepPointCoord]
      rw [show j + 3 + 1 = j + 4 by omega]
      by_cases hc : (j + 4) % 4 = 0 ∨ (j + 4) % 4 = 1
      · simp only [hc, ite_true]
        rw [ih (j + 1) (by omega) (by omega)]
        rfl
      · simp only [hc, ite_false]

/-- Alternating `(line, point)` trajectory of a zero-edge walk with forward increment tuple `ω`. -/
def walkPairInf {R : Type*} [CommRing R] (ω : List R) : ℕ → (ℕ → R) × (ℕ → R)
  | 0 => (0, 0)
  | t + 1 =>
    let cur := walkPairInf ω t
    let l' := stepLineInfR cur.2 (cur.1 0 + ω.getD (2 * t) 0)
    (l', stepPointInfR l' (cur.2 0 + ω.getD (2 * t + 1) 0))

/-- A tuple `ω` of forward first-coordinate increments is a zero-edge backtrackless circuit of
`D(k, R)` if `ω` has even length `≥ 4`, all entries nonzero, and the rooted walk returns to
`([0], (0))` on the first `k` coordinates. -/
def ZeroEdgeCircuit {R : Type*} [CommRing R] (k : ℕ) (ω : List R) : Prop :=
  4 ≤ ω.length ∧ Even ω.length ∧ (∀ x ∈ ω, x ≠ 0) ∧
  (∀ j < k, (walkPairInf ω (ω.length / 2)).1 j = 0 ∧ (walkPairInf ω (ω.length / 2)).2 j = 0)

/-- Any zero-edge circuit `ω` of `D(k, R)` (`k ≥ 1`) yields a `ClosedNBWalk (DGraph k R) ω.length`. -/
theorem closedNBWalk_of_zeroEdgeCircuit {k : ℕ} {R : Type*} [CommRing R] (hk : 1 ≤ k)
    {ω : List R} (hc : ZeroEdgeCircuit k ω) :
    ClosedNBWalk (DGraph k R) ω.length := by
  rcases hc with ⟨hlen4, heven, hnz, hclose⟩
  rcases heven with ⟨L, hLlen⟩
  have h2L : ω.length = 2 * L := by omega
  have hL2 : 2 ≤ L := by omega
  have hdiv : ω.length / 2 = L := by omega
  rw [hdiv] at hclose
  let v : Fin ω.length → Vertex k R := fun i =>
    if Even i.val then
      Sum.inr (fun j : Fin k => (walkPairInf ω (i.val / 2)).1 j.val)
    else
      Sum.inl (fun j : Fin k => (walkPairInf ω (i.val / 2)).2 j.val)
  have hstepL_adj : ∀ t, PLAdj k R
      (fun j : Fin k => (walkPairInf ω t).2 j.val)
      (fun j : Fin k => (walkPairInf ω (t + 1)).1 j.val) := by
    intro t
    have heq : (fun j : Fin k => (walkPairInf ω (t + 1)).1 j.val) =
        stepLine (fun j : Fin k => (walkPairInf ω t).2 j.val)
          ((walkPairInf ω t).1 0 + ω.getD (2 * t) 0) := by
      funext j
      exact stepLineInfR_eq_stepLine (walkPairInf ω t).2 _ j.val j.isLt
    rw [heq]; exact stepLine_adj _ _
  have hstepP_adj : ∀ t, PLAdj k R
      (fun j : Fin k => (walkPairInf ω (t + 1)).2 j.val)
      (fun j : Fin k => (walkPairInf ω (t + 1)).1 j.val) := by
    intro t
    have heq : (fun j : Fin k => (walkPairInf ω (t + 1)).2 j.val) =
        stepPoint (fun j : Fin k => (walkPairInf ω (t + 1)).1 j.val)
          ((walkPairInf ω t).2 0 + ω.getD (2 * t + 1) 0) := by
      funext j
      exact stepPointInfR_eq_stepPoint (walkPairInf ω (t + 1)).1 _ j.val j.isLt
    rw [heq]; exact stepPoint_adj _ _
  have h0_adj : PLAdj k R (fun j : Fin k => (walkPairInf ω 0).2 j.val)
      (fun j : Fin k => (walkPairInf ω 0).1 j.val) := by
    intro ⟨j, hjlt⟩ hj1
    simp only [walkPairInf, Pi.zero_apply, add_zero, rhsD, show 0 < k by omega, ↓reduceDIte]
    split_ifs <;> simp
  refine ⟨by omega, v, ?_, ?_⟩
  · intro ⟨i, hilt⟩
    by_cases hei : Even i
    · have hno : ¬ Even (i + 1) := by rcases hei with ⟨m, rfl⟩; intro ⟨m', hm'⟩; omega
      have hlt1 : i + 1 < ω.length := by rcases hei with ⟨m, rfl⟩; omega
      have hmod : (i + 1) % ω.length = i + 1 := Nat.mod_eq_of_lt hlt1
      have hdiv1 : (i + 1) / 2 = i / 2 := by rcases hei with ⟨m, rfl⟩; omega
      dsimp only [DGraph, AdjD, v]
      simp only [hmod, hei, hno, ite_true, ite_false, hdiv1]
      rcases Nat.eq_zero_or_pos (i / 2) with h0 | hpos
      · rw [h0]; exact h0_adj
      · obtain ⟨t, ht⟩ : ∃ t, i / 2 = t + 1 := ⟨i / 2 - 1, by omega⟩
        rw [ht]; exact hstepP_adj t
    · have hoi : Odd i := Nat.not_even_iff_odd.1 hei
      by_cases hlast : i + 1 < ω.length
      · have he1 : Even (i + 1) := by rcases hoi with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
        have hmod : (i + 1) % ω.length = i + 1 := Nat.mod_eq_of_lt hlast
        have hdiv1 : (i + 1) / 2 = i / 2 + 1 := by rcases hoi with ⟨m, rfl⟩; omega
        dsimp only [DGraph, AdjD, v]
        simp only [hmod, hei, he1, ite_true, ite_false, hdiv1]
        exact hstepL_adj (i / 2)
      · have hi_eq : i + 1 = ω.length := by omega
        have hmod : (i + 1) % ω.length = 0 := by rw [hi_eq, Nat.mod_self]
        have hdiv_i : i / 2 + 1 = L := by omega
        dsimp only [DGraph, AdjD, v]
        simp only [hmod, hei, Even.zero, ite_true, ite_false, Nat.zero_div]
        have hL0 : (fun j : Fin k => (walkPairInf ω 0).1 j.val) =
            (fun j : Fin k => (walkPairInf ω L).1 j.val) := by
          funext j; exact (hclose j.val j.isLt).1.symm
        rw [hL0, ← hdiv_i]
        exact hstepL_adj (i / 2)
  · intro ⟨i, hilt⟩ heq
    have hfc := congrArg (firstCoord (show 0 < k by omega)) heq
    by_cases hei : Even i
    · have hdiv_lt : i / 2 < L := by omega
      have h2t_lt : 2 * (i / 2) < ω.length := by omega
      have he2 : Even ((i + 2) % ω.length) := by
        by_cases hlt2 : i + 2 < ω.length
        · rw [Nat.mod_eq_of_lt hlt2]; rcases hei with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
        · have hm : (i + 2) % ω.length = 0 := by
            have : i + 2 = ω.length := by rcases hei with ⟨m, rfl⟩; omega
            rw [this, Nat.mod_self]
          rw [hm]; exact Even.zero
      dsimp only [v] at hfc
      simp only [hei, he2, ite_true, firstCoord] at hfc
      have hnext : (walkPairInf ω (((i + 2) % ω.length) / 2)).1 0 =
          (walkPairInf ω (i / 2 + 1)).1 0 := by
        by_cases hlt2 : i + 2 < ω.length
        · rw [Nat.mod_eq_of_lt hlt2, show (i + 2) / 2 = i / 2 + 1 by omega]
        · have hm : (i + 2) % ω.length = 0 := by
            have : i + 2 = ω.length := by rcases hei with ⟨m, rfl⟩; omega
            rw [this, Nat.mod_self]
          have hL_eq : i / 2 + 1 = L := by rcases hei with ⟨m, rfl⟩; omega
          rw [hm, Nat.zero_div, hL_eq]
          exact (hclose 0 (by omega)).1.symm
      rw [hnext] at hfc
      simp only [walkPairInf, stepLineInfR] at hfc
      have hzero : ω.getD (2 * (i / 2)) 0 = 0 := by linear_combination -hfc
      have hmem : ω.getD (2 * (i / 2)) 0 ∈ ω := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2t_lt, Option.getD_some]
        exact List.getElem_mem h2t_lt
      exact hnz _ hmem hzero
    · have hoi : Odd i := Nat.not_even_iff_odd.1 hei
      have hdiv_lt : i / 2 < L := by omega
      have h2t1_lt : 2 * (i / 2) + 1 < ω.length := by omega
      have hno2 : ¬ Even ((i + 2) % ω.length) := by
        by_cases hlt2 : i + 2 < ω.length
        · rw [Nat.mod_eq_of_lt hlt2]; rcases hoi with ⟨m, rfl⟩; intro ⟨m', hm'⟩; omega
        · have hm : (i + 2) % ω.length = 1 := by
            have : i + 2 = ω.length + 1 := by rcases hoi with ⟨m, rfl⟩; omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; exact Nat.not_even_one
      dsimp only [v] at hfc
      simp only [hei, hno2, ite_false, firstCoord] at hfc
      have hnext : (walkPairInf ω (((i + 2) % ω.length) / 2)).2 0 =
          (walkPairInf ω (i / 2 + 1)).2 0 := by
        by_cases hlt2 : i + 2 < ω.length
        · rw [Nat.mod_eq_of_lt hlt2, show (i + 2) / 2 = i / 2 + 1 by omega]
        · have hm : (i + 2) % ω.length = 1 := by
            have : i + 2 = ω.length + 1 := by rcases hoi with ⟨m, rfl⟩; omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hL_eq : i / 2 + 1 = L := by rcases hoi with ⟨m, rfl⟩; omega
          rw [hm, show 1 / 2 = 0 by decide, hL_eq]
          exact (hclose 0 (by omega)).2.symm
      rw [hnext] at hfc
      simp only [walkPairInf, stepPointInfR] at hfc
      have hzero : ω.getD (2 * (i / 2) + 1) 0 = 0 := by linear_combination -hfc
      have hmem : ω.getD (2 * (i / 2) + 1) 0 ∈ ω := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2t1_lt, Option.getD_some]
        exact List.getElem_mem h2t1_lt
      exact hnz _ hmem hzero

/-- **XCT Lemma 1 (exact coordinate formula for zero-edge walks in `D(k, R)`):**
for every `t ≥ 1` with `2 * t ≤ ω.length`, every coordinate of `walkPairInf ω t` is expressed
explicitly in terms of `rhoZ` on `U = ω.take (2 * t - 1)` and `W = ω.take (2 * t)`. -/
theorem walkPairInf_eq_rhoZ {R : Type*} [CommRing R] (ω : List R) :
    ∀ t : ℕ, 1 ≤ t → 2 * t ≤ ω.length →
      let U := ω.take (2 * t - 1)
      let W := ω.take (2 * t)
      let L := (walkPairInf ω t).1
      let P := (walkPairInf ω t).2
      L 0 = rhoZ ((t : ℤ) - 1) U ∧
      P 0 = rhoZ ((t : ℤ) - 1) W.tail ∧
      L 1 = rhoZ ((t : ℤ) - 2) U.tail ∧
      (∀ j : ℕ, L (4 * j + 1) = P 0 * rhoZ ((t : ℤ) - 1 - j) U - rhoZ ((t : ℤ) - 1 - j) W) ∧
      (∀ j : ℕ, P (4 * j + 1) = rhoZ ((t : ℤ) - 1 - j) W) ∧
      (∀ j : ℕ, L (4 * j + 2) = P 0 * rhoZ ((t : ℤ) - 2 - j) U.tail - rhoZ ((t : ℤ) - 2 - j) W.tail) ∧
      (∀ j : ℕ, P (4 * j + 2) = rhoZ ((t : ℤ) - 2 - j) W.tail) ∧
      (∀ j : ℕ, L (4 * j + 3) = rhoZ ((t : ℤ) - 2 - j) U) ∧
      (∀ j : ℕ, P (4 * j + 3) = L 0 * rhoZ ((t : ℤ) - 1 - j) W - rhoZ ((t : ℤ) - 2 - j) U) ∧
      (∀ j : ℕ, L (4 * j + 4) = rhoZ ((t : ℤ) - 3 - j) U.tail) ∧
      (∀ j : ℕ, P (4 * j + 4) = L 0 * rhoZ ((t : ℤ) - 2 - j) W.tail - rhoZ ((t : ℤ) - 3 - j) U.tail) := by
  intro t ht hlen
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · -- Base case `t = 1`
      have h0lt : 0 < ω.length := by omega
      have h1lt : 1 < ω.length := by omega
      have hU : ω.take 1 = [ω[0]] := by
        cases ω with
        | nil => simp at hlen
        | cons u rest => rfl
      have hW : ω.take 2 = [ω[0], ω[1]] := by
        cases ω with
        | nil => simp at hlen
        | cons u rest =>
          cases rest with
          | nil => simp at hlen
          | cons v rest' => rfl
      have hget0 : ω.getD 0 0 = ω[0] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0lt, Option.getD_some]
      have hget1 : ω.getD 1 0 = ω[1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1lt, Option.getD_some]
      have hL_step : ∀ j, 1 ≤ j → (walkPairInf ω 1).1 j = 0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ihj =>
          intro hj
          match j with
          | 0 => omega
          | 1 => simp [walkPairInf, stepLineInfR]
          | 2 =>
            simp only [walkPairInf, stepLineInfR, Pi.zero_apply, zero_mul, sub_zero]
          | j + 3 =>
            simp only [walkPairInf, stepLineInfR, Pi.zero_apply]
            split_ifs <;> simp
      have hL0 : (walkPairInf ω 1).1 0 = ω[0] := by
        simp only [walkPairInf, stepLineInfR, Pi.zero_apply, mul_zero, zero_add, hget0]
      have hP0 : (walkPairInf ω 1).2 0 = ω[1] := by
        simp only [walkPairInf, stepPointInfR, Pi.zero_apply, mul_zero, zero_add, hget1]
      have hP1 : (walkPairInf ω 1).2 1 = ω[1] * ω[0] := by
        have hstep : (walkPairInf ω 1).2 1 =
            (walkPairInf ω 1).2 0 * (walkPairInf ω 1).1 0 - (walkPairInf ω 1).1 1 := rfl
        rw [hstep, hP0, hL0, hL_step 1 le_rfl, sub_zero]
      have hP2 : (walkPairInf ω 1).2 2 = 0 := by
        have hstep : (walkPairInf ω 1).2 2 =
            (walkPairInf ω 1).2 0 * (walkPairInf ω 1).1 1 - (walkPairInf ω 1).1 2 := rfl
        rw [hstep, hL_step 1 le_rfl, hL_step 2 (by omega), mul_zero, sub_zero]
      have hP_ge3 : ∀ j, 3 ≤ j → (walkPairInf ω 1).2 j =
          if j = 3 then ω[1] * ω[0] * ω[0] else 0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ihj =>
          intro hj
          match j with
          | 0 | 1 | 2 => omega
          | 3 =>
            have hstep : (walkPairInf ω 1).2 3 =
                (walkPairInf ω 1).2 1 * (walkPairInf ω 1).1 0 - (walkPairInf ω 1).1 3 := rfl
            simp only [ite_true]
            rw [hstep, hP1, hL0, hL_step 3 (by omega), sub_zero]
          | 4 =>
            have hstep : (walkPairInf ω 1).2 4 =
                (walkPairInf ω 1).2 2 * (walkPairInf ω 1).1 0 - (walkPairInf ω 1).1 4 := rfl
            simp only [show (4 : ℕ) ≠ 3 by decide, ite_false]
            rw [hstep, hP2, zero_mul, hL_step 4 (by omega), sub_zero]
          | j + 5 =>
            have hne3 : j + 5 ≠ 3 := by omega
            simp only [hne3, ite_false]
            have hstep : (walkPairInf ω 1).2 (j + 5) =
                if (j + 6) % 4 = 0 ∨ (j + 6) % 4 = 1 then
                  (walkPairInf ω 1).2 (j + 3) * (walkPairInf ω 1).1 0 - (walkPairInf ω 1).1 (j + 5)
                else
                  (walkPairInf ω 1).2 0 * (walkPairInf ω 1).1 (j + 3) - (walkPairInf ω 1).1 (j + 5) :=
              rfl
            rw [hstep, hL_step (j + 5) (by omega), hL_step (j + 3) (by omega), sub_zero, sub_zero, mul_zero]
            split_ifs with hcond
            · have hne_j3 : j + 3 ≠ 3 := by omega
              rw [ihj (j + 3) (by omega) (by omega)]
              simp only [hne_j3, ↓reduceIte, zero_mul]
            · rfl
      dsimp only
      rw [show 2 * 1 - 1 = 1 by decide, show 2 * 1 = 2 by decide, hU, hW]
      simp only [zero_add, Nat.cast_one]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hL0, rhoZ, rho]
      · simp [hP0, rhoZ, rho]
      · rw [hL_step 1 le_rfl]; simp [rhoZ]
      · intro j
        rw [hL_step (4 * j + 1) (by omega), hP0]
        cases j with
        | zero => simp [rhoZ, rho]; ring
        | succ j =>
          rw [rhoZ_neg (by omega), rhoZ_neg (by omega)]; ring
      · intro j
        cases j with
        | zero => simp [hP1, rhoZ, rho]; ring
        | succ j =>
          rw [hP_ge3 (4 * (j + 1) + 1) (by omega), rhoZ_neg (by omega)]
          simp [show 4 * (j + 1) + 1 ≠ 3 by omega]
      · intro j
        rw [hL_step (4 * j + 2) (by omega), rhoZ_neg (by omega), rhoZ_neg (by omega)]; ring
      · intro j
        rw [rhoZ_neg (by omega)]
        cases j with
        | zero => exact hP2
        | succ j =>
          rw [hP_ge3 (4 * (j + 1) + 2) (by omega)]
          simp [show 4 * (j + 1) + 2 ≠ 3 by omega]
      · intro j
        rw [hL_step (4 * j + 3) (by omega), rhoZ_neg (by omega)]
      · intro j
        cases j with
        | zero =>
          rw [hP_ge3 3 le_rfl, hL0]
          have h0 : rhoZ ((1 : ℤ) - 1 - ↑(0 : ℕ)) [ω[0], ω[1]] = ω[0] * ω[1] := by
            rw [show (1 : ℤ) - 1 - ↑(0 : ℕ) = ↑(0 : ℕ) by omega, rhoZ_ofNat]
            simp [rho]
          have hneg : rhoZ ((1 : ℤ) - 2 - ↑(0 : ℕ)) [ω[0]] = 0 :=
            rhoZ_neg (by omega) _
          rw [h0, hneg]
          simp only [↓reduceIte]
          ring
        | succ j =>
          rw [hP_ge3 (4 * (j + 1) + 3) (by omega), rhoZ_neg (by omega), rhoZ_neg (by omega)]
          simp
      · intro j
        rw [hL_step (4 * j + 4) (by omega), rhoZ_neg (by omega)]
      · intro j
        rw [hP_ge3 (4 * j + 4) (by omega), rhoZ_neg (by omega), rhoZ_neg (by omega)]
        simp [show 4 * j + 4 ≠ 3 by omega]
    · -- Inductive step `t → t + 1` (`1 ≤ t`)
      have prev := ih ht1 (by omega)
      dsimp only at prev ⊢
      rcases prev with ⟨hL0_p, hP0_p, hL1_p, hL41_p, hP41_p, hL42_p, hP42_p, hL43_p, hP43_p, hL44_p, hP44_p⟩
      let u := ω.getD (2 * t) 0
      let v := ω.getD (2 * t + 1) 0
      have h2t_lt : 2 * t < ω.length := by omega
      have h2t1_lt : 2 * t + 1 < ω.length := by omega
      have hu_eq : u = ω[2 * t] := by
        simp only [u, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2t_lt, Option.getD_some]
      have hv_eq : v = ω[2 * t + 1] := by
        simp only [v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2t1_lt, Option.getD_some]
      -- List slice identities
      have hU_next : ω.take (2 * (t + 1) - 1) = ω.take (2 * t) ++ [u] := by
        rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, List.take_succ_eq_append_getElem h2t_lt, hu_eq]
      have hW_next : ω.take (2 * (t + 1)) = ω.take (2 * (t + 1) - 1) ++ [v] := by
        rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
          show 2 * (t + 1) = (2 * t + 1) + 1 by omega,
          List.take_succ_eq_append_getElem h2t1_lt, hv_eq]
      have hW_ne : ω.take (2 * t) ≠ [] := by
        intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : 2 * t ≤ ω.length)] at this; omega
      have hU_next_ne : ω.take (2 * (t + 1) - 1) ≠ [] := by rw [hU_next]; simp
      have hW_tail_ne : (ω.take (2 * t)).tail ≠ [] := by
        intro h; have := congrArg List.length h
        simp [Nat.min_eq_left (by omega : 2 * t ≤ ω.length)] at this; omega
      have hU_next_tail_ne : (ω.take (2 * (t + 1) - 1)).tail ≠ [] := by
        rw [hU_next, List.tail_append_of_ne_nil hW_ne]; simp
      have hW_dl : (ω.take (2 * t)).dropLast = ω.take (2 * t - 1) := by
        have h1 : ω.take (2 * t) = ω.take (2 * t - 1) ++ [ω[2 * t - 1]'(by omega)] := by
          conv_lhs => rw [show 2 * t = (2 * t - 1) + 1 by omega]
          exact List.take_succ_eq_append_getElem (by omega)
        rw [h1, dropLast_append_one]
      have hU_next_dl : (ω.take (2 * (t + 1) - 1)).dropLast = ω.take (2 * t) := by
        rw [hU_next, dropLast_append_one]
      have hU_next_tail : (ω.take (2 * (t + 1) - 1)).tail = (ω.take (2 * t)).tail ++ [u] := by
        rw [hU_next, List.tail_append_of_ne_nil hW_ne]
      have hW_next_tail : (ω.take (2 * (t + 1))).tail = (ω.take (2 * (t + 1) - 1)).tail ++ [v] := by
        rw [hW_next, List.tail_append_of_ne_nil hU_next_ne]
      have hW_tail_dl : (ω.take (2 * t)).tail.dropLast = (ω.take (2 * t - 1)).tail := by
        rw [List.tail_dropLast.symm, hW_dl]
      have hU_next_tail_dl : (ω.take (2 * (t + 1) - 1)).tail.dropLast = (ω.take (2 * t)).tail := by
        rw [hU_next_tail, dropLast_append_one]
      -- First coordinates `L 0` and `P 0`
      have hL0 : (walkPairInf ω (t + 1)).1 0 = rhoZ ((↑(t + 1) : ℤ) - 1) (ω.take (2 * (t + 1) - 1)) := by
        change (walkPairInf ω t).1 0 + u = _
        rw [hL0_p, hU_next, rhoZ_append_singleton hW_ne u, hW_dl]
        have heq1 : ((↑(t + 1) : ℤ) - 1) = (t : ℤ) := by push_cast; omega
        have heq2 : ((t : ℤ) - 1) = (t : ℤ) - 1 := rfl
        rw [heq1]
        have hr1 : rhoZ (t : ℤ) (ω.take (2 * t)) = 1 := by
          rw [rhoZ_ofNat]
          exact rho_half_even _ t (by simp [Nat.min_eq_left (by omega : 2 * t ≤ ω.length)])
        rw [hr1]; ring
      have hP0 : (walkPairInf ω (t + 1)).2 0 = rhoZ ((↑(t + 1) : ℤ) - 1) (ω.take (2 * (t + 1))).tail := by
        change (walkPairInf ω t).2 0 + v = _
        rw [hP0_p, hW_next_tail, rhoZ_append_singleton hU_next_tail_ne v, hU_next_tail_dl]
        have heq1 : ((↑(t + 1) : ℤ) - 1) = (t : ℤ) := by push_cast; omega
        rw [heq1]
        have hr1 : rhoZ (t : ℤ) (ω.take (2 * (t + 1) - 1)).tail = 1 := by
          rw [rhoZ_ofNat]
          exact rho_half_even _ t (by simp [Nat.min_eq_left (by omega : 2 * (t + 1) - 1 ≤ ω.length)]; omega)
        rw [hr1]; ring
      -- Coordinate `L 1`
      have hL1 : (walkPairInf ω (t + 1)).1 1 = rhoZ ((↑(t + 1) : ℤ) - 2) (ω.take (2 * (t + 1) - 1)).tail := by
        change (walkPairInf ω t).2 0 * ((walkPairInf ω t).1 0 + u) - (walkPairInf ω t).2 1 = _
        have hsub : (walkPairInf ω t).2 0 * (walkPairInf ω t).1 0 - (walkPairInf ω t).2 1 =
            (walkPairInf ω t).1 1 := by
          have h0 := hL41_p 0
          have hp0 := hP41_p 0
          simp only [mul_zero, zero_add, Nat.cast_zero, sub_zero] at h0 hp0
          rw [hL0_p, hp0] at *; linear_combination -h0
        have hstep : (walkPairInf ω t).2 0 * ((walkPairInf ω t).1 0 + u) - (walkPairInf ω t).2 1 =
            u * (walkPairInf ω t).2 0 + (walkPairInf ω t).1 1 := by
          linear_combination hsub
        rw [hstep, hP0_p, hL1_p, hU_next_tail, rhoZ_append_singleton hW_tail_ne u, hW_tail_dl]
        have heq2 : ((↑(t + 1) : ℤ) - 2 - 1) = (t : ℤ) - 2 := by push_cast; omega
        have heq1 : ((↑(t + 1) : ℤ) - 2) = (t : ℤ) - 1 := by push_cast; omega
        rw [heq2, heq1]
      -- Coordinate `L (4j + 3)` (`j ≥ 0`)
      have hL43 : ∀ j : ℕ, (walkPairInf ω (t + 1)).1 (4 * j + 3) =
          rhoZ ((↑(t + 1) : ℤ) - 2 - j) (ω.take (2 * (t + 1) - 1)) := by
        intro j
        have hstep : (walkPairInf ω (t + 1)).1 (4 * j + 3) =
            (walkPairInf ω t).2 (4 * j + 1) * ((walkPairInf ω t).1 0 + u) -
              (walkPairInf ω t).2 (4 * j + 3) := by
          change stepLineInfR (walkPairInf ω t).2 _ (4 * j + 3) = _
          simp only [stepLineInfR, show (4 * j + 4) % 4 = 0 by omega, true_or, ite_true]
          rfl
        rw [hstep, hP41_p j, hP43_p j, hU_next, rhoZ_append_singleton hW_ne u, hW_dl]
        have heq2 : ((↑(t + 1) : ℤ) - 2 - j - 1) = (t : ℤ) - 2 - j := by push_cast; omega
        have heq1 : ((↑(t + 1) : ℤ) - 2 - j) = (t : ℤ) - 1 - j := by push_cast; omega
        rw [heq2, heq1]; ring
      -- Coordinate `L (4j + 4)` (`j ≥ 0`)
      have hL44 : ∀ j : ℕ, (walkPairInf ω (t + 1)).1 (4 * j + 4) =
          rhoZ ((↑(t + 1) : ℤ) - 3 - j) (ω.take (2 * (t + 1) - 1)).tail := by
        intro j
        have hstep : (walkPairInf ω (t + 1)).1 (4 * j + 4) =
            (walkPairInf ω t).2 (4 * j + 2) * ((walkPairInf ω t).1 0 + u) -
              (walkPairInf ω t).2 (4 * j + 4) := by
          change stepLineInfR (walkPairInf ω t).2 _ ((4 * j + 1) + 3) = _
          simp only [stepLineInfR, show (4 * j + 1 + 4) % 4 = 1 by omega, or_true, ite_true]
          rfl
        rw [hstep, hP42_p j, hP44_p j, hU_next_tail, rhoZ_append_singleton hW_tail_ne u, hW_tail_dl]
        have heq2 : ((↑(t + 1) : ℤ) - 3 - j - 1) = (t : ℤ) - 3 - j := by push_cast; omega
        have heq1 : ((↑(t + 1) : ℤ) - 3 - j) = (t : ℤ) - 2 - j := by push_cast; omega
        rw [heq2, heq1]; ring
      -- Coordinate `L (4j + 1)` (`j ≥ 0`)
      have hL41 : ∀ j : ℕ, (walkPairInf ω (t + 1)).1 (4 * j + 1) =
          (walkPairInf ω (t + 1)).2 0 * rhoZ ((↑(t + 1) : ℤ) - 1 - j) (ω.take (2 * (t + 1) - 1)) -
            rhoZ ((↑(t + 1) : ℤ) - 1 - j) (ω.take (2 * (t + 1))) := by
        intro j
        have hP0_sub : (walkPairInf ω t).2 0 = (walkPairInf ω (t + 1)).2 0 - v := by
          change (walkPairInf ω t).2 0 = ((walkPairInf ω t).2 0 + v) - v; ring
        have hstep : (walkPairInf ω (t + 1)).1 (4 * j + 1) =
            (walkPairInf ω t).2 0 * rhoZ ((↑(t + 1) : ℤ) - 1 - j) (ω.take (2 * (t + 1) - 1)) -
              (walkPairInf ω t).2 (4 * j + 1) := by
          cases j with
          | zero =>
            simp only [mul_zero, zero_add, Nat.cast_zero, sub_zero]
            rw [← hL0]
            rfl
          | succ j =>
            have hidx : 4 * (j + 1) + 1 = (4 * j + 2) + 3 := by omega
            have hstep' : (walkPairInf ω (t + 1)).1 ((4 * j + 2) + 3) =
                (walkPairInf ω t).2 0 * (walkPairInf ω (t + 1)).1 (4 * j + 3) -
                  (walkPairInf ω t).2 ((4 * j + 2) + 3) := by
              change stepLineInfR (walkPairInf ω t).2 _ ((4 * j + 2) + 3) = _
              have hn : ¬ ((4 * j + 2 + 4) % 4 = 0 ∨ (4 * j + 2 + 4) % 4 = 1) := by omega
              simp only [stepLineInfR, hn, ite_false]
              rfl
            rw [hidx, hstep', hL43 j]
            have heq : ((↑(t + 1) : ℤ) - 2 - ↑j) = ((↑(t + 1) : ℤ) - 1 - ↑(j + 1)) := by
              push_cast; omega
            rw [heq]
        rw [hstep, hP0_sub, hP41_p j, hW_next, rhoZ_append_singleton hU_next_ne v, hU_next_dl]
        have heq : ((↑(t + 1) : ℤ) - 1 - j - 1) = (t : ℤ) - 1 - j := by push_cast; omega
        rw [heq]; ring
      -- Coordinate `L (4j + 2)` (`j ≥ 0`)
      have hL42 : ∀ j : ℕ, (walkPairInf ω (t + 1)).1 (4 * j + 2) =
          (walkPairInf ω (t + 1)).2 0 * rhoZ ((↑(t + 1) : ℤ) - 2 - j) (ω.take (2 * (t + 1) - 1)).tail -
            rhoZ ((↑(t + 1) : ℤ) - 2 - j) (ω.take (2 * (t + 1))).tail := by
        intro j
        have hP0_sub : (walkPairInf ω t).2 0 = (walkPairInf ω (t + 1)).2 0 - v := by
          change (walkPairInf ω t).2 0 = ((walkPairInf ω t).2 0 + v) - v; ring
        have hstep : (walkPairInf ω (t + 1)).1 (4 * j + 2) =
            (walkPairInf ω t).2 0 * rhoZ ((↑(t + 1) : ℤ) - 2 - j) (ω.take (2 * (t + 1) - 1)).tail -
              (walkPairInf ω t).2 (4 * j + 2) := by
          cases j with
          | zero =>
            simp only [mul_zero, zero_add, Nat.cast_zero, sub_zero]
            rw [← hL1]
            rfl
          | succ j =>
            have hidx : 4 * (j + 1) + 2 = (4 * j + 3) + 3 := by omega
            have hstep' : (walkPairInf ω (t + 1)).1 ((4 * j + 3) + 3) =
                (walkPairInf ω t).2 0 * (walkPairInf ω (t + 1)).1 (4 * j + 4) -
                  (walkPairInf ω t).2 ((4 * j + 3) + 3) := by
              change stepLineInfR (walkPairInf ω t).2 _ ((4 * j + 3) + 3) = _
              have hn : ¬ ((4 * j + 3 + 4) % 4 = 0 ∨ (4 * j + 3 + 4) % 4 = 1) := by omega
              simp only [stepLineInfR, hn, ite_false]
              rfl
            rw [hidx, hstep', hL44 j]
            have heq : ((↑(t + 1) : ℤ) - 3 - ↑j) = ((↑(t + 1) : ℤ) - 2 - ↑(j + 1)) := by
              push_cast; omega
            rw [heq]
        rw [hstep, hP0_sub, hP42_p j, hW_next_tail, rhoZ_append_singleton hU_next_tail_ne v,
          hU_next_tail_dl]
        have heq : ((↑(t + 1) : ℤ) - 2 - j - 1) = (t : ℤ) - 2 - j := by push_cast; omega
        rw [heq]; ring
      -- Point coordinates `P (4j + 1)`, `P (4j + 2)`, `P (4j + 3)`, `P (4j + 4)`
      have hP41 : ∀ j : ℕ, (walkPairInf ω (t + 1)).2 (4 * j + 1) =
          rhoZ ((↑(t + 1) : ℤ) - 1 - j) (ω.take (2 * (t + 1))) := by
        intro j
        cases j with
        | zero =>
          simp only [mul_zero, zero_add, Nat.cast_zero, sub_zero]
          have hstep : (walkPairInf ω (t + 1)).2 1 =
              (walkPairInf ω (t + 1)).2 0 * (walkPairInf ω (t + 1)).1 0 -
                (walkPairInf ω (t + 1)).1 1 := rfl
          have h0 := hL41 0
          simp only [mul_zero, zero_add, Nat.cast_zero, sub_zero] at h0
          rw [hstep, hL0, h0]; ring
        | succ j =>
          have hidx : 4 * (j + 1) + 1 = (4 * j + 2) + 3 := by omega
          have hstep : (walkPairInf ω (t + 1)).2 ((4 * j + 2) + 3) =
              (walkPairInf ω (t + 1)).2 0 * (walkPairInf ω (t + 1)).1 (4 * j + 3) -
                (walkPairInf ω (t + 1)).1 ((4 * j + 2) + 3) := by
            change stepPointInfR (walkPairInf ω (t + 1)).1 _ ((4 * j + 2) + 3) = _
            have hn : ¬ ((4 * j + 2 + 4) % 4 = 0 ∨ (4 * j + 2 + 4) % 4 = 1) := by omega
            simp only [stepPointInfR, hn, ite_false]; rfl
          rw [hidx, hstep, hL43 j, ← hidx, hL41 (j + 1)]
          have heq : ((↑(t + 1) : ℤ) - 2 - ↑j) = ((↑(t + 1) : ℤ) - 1 - ↑(j + 1)) := by
            push_cast; omega
          rw [heq]; ring
      have hP42 : ∀ j : ℕ, (walkPairInf ω (t + 1)).2 (4 * j + 2) =
          rhoZ ((↑(t + 1) : ℤ) - 2 - j) (ω.take (2 * (t + 1))).tail := by
        intro j
        cases j with
        | zero =>
          simp only [mul_zero, zero_add, Nat.cast_zero, sub_zero]
          have hstep : (walkPairInf ω (t + 1)).2 2 =
              (walkPairInf ω (t + 1)).2 0 * (walkPairInf ω (t + 1)).1 1 -
                (walkPairInf ω (t + 1)).1 2 := rfl
          have h0 := hL42 0
          simp only [mul_zero, zero_add, Nat.cast_zero, sub_zero] at h0
          rw [hstep, hL1, h0]; ring
        | succ j =>
          have hidx : 4 * (j + 1) + 2 = (4 * j + 3) + 3 := by omega
          have hstep : (walkPairInf ω (t + 1)).2 ((4 * j + 3) + 3) =
              (walkPairInf ω (t + 1)).2 0 * (walkPairInf ω (t + 1)).1 (4 * j + 4) -
                (walkPairInf ω (t + 1)).1 ((4 * j + 3) + 3) := by
            change stepPointInfR (walkPairInf ω (t + 1)).1 _ ((4 * j + 3) + 3) = _
            have hn : ¬ ((4 * j + 3 + 4) % 4 = 0 ∨ (4 * j + 3 + 4) % 4 = 1) := by omega
            simp only [stepPointInfR, hn, ite_false]; rfl
          rw [hidx, hstep, hL44 j, ← hidx, hL42 (j + 1)]
          have heq : ((↑(t + 1) : ℤ) - 3 - ↑j) = ((↑(t + 1) : ℤ) - 2 - ↑(j + 1)) := by
            push_cast; omega
          rw [heq]; ring
      have hP43 : ∀ j : ℕ, (walkPairInf ω (t + 1)).2 (4 * j + 3) =
          (walkPairInf ω (t + 1)).1 0 * rhoZ ((↑(t + 1) : ℤ) - 1 - j) (ω.take (2 * (t + 1))) -
            rhoZ ((↑(t + 1) : ℤ) - 2 - j) (ω.take (2 * (t + 1) - 1)) := by
        intro j
        have hstep : (walkPairInf ω (t + 1)).2 (4 * j + 3) =
            (walkPairInf ω (t + 1)).2 (4 * j + 1) * (walkPairInf ω (t + 1)).1 0 -
              (walkPairInf ω (t + 1)).1 (4 * j + 3) := by
          change stepPointInfR (walkPairInf ω (t + 1)).1 _ (4 * j + 3) = _
          simp only [stepPointInfR, show (4 * j + 4) % 4 = 0 by omega, true_or, ite_true]
          rfl
        rw [hstep, hP41 j, hL43 j]; ring
      have hP44 : ∀ j : ℕ, (walkPairInf ω (t + 1)).2 (4 * j + 4) =
          (walkPairInf ω (t + 1)).1 0 * rhoZ ((↑(t + 1) : ℤ) - 2 - j) (ω.take (2 * (t + 1))).tail -
            rhoZ ((↑(t + 1) : ℤ) - 3 - j) (ω.take (2 * (t + 1) - 1)).tail := by
        intro j
        have hstep : (walkPairInf ω (t + 1)).2 (4 * j + 4) =
            (walkPairInf ω (t + 1)).2 (4 * j + 2) * (walkPairInf ω (t + 1)).1 0 -
              (walkPairInf ω (t + 1)).1 (4 * j + 4) := by
          change stepPointInfR (walkPairInf ω (t + 1)).1 _ ((4 * j + 1) + 3) = _
          simp only [stepPointInfR, show (4 * j + 1 + 4) % 4 = 1 by omega, or_true, ite_true]
          rfl
        rw [hstep, hP42 j, hL44 j]; ring
      exact ⟨hL0, hP0, hL1, hL41, hP41, hL42, hP42, hL43, hP43, hL44, hP44⟩

/-- Exact characterization of `ZeroEdgeCircuit k ω` (`k ≥ 2`, `ω.length = 2 * L`, `L ≥ 2`) in terms
of vanishing of `rhoZ` on `ω`, `ω.dropLast`, `ω.tail`, and `ω.tail.dropLast`. -/
theorem zeroEdgeCircuit_iff_rhoZ {R : Type*} [CommRing R] {k L : ℕ} (hk : 2 ≤ k) (hL : 2 ≤ L)
    {ω : List R} (hlen : ω.length = 2 * L) (hnz : ∀ x ∈ ω, x ≠ 0) :
    ZeroEdgeCircuit k ω ↔
      rhoZ ((L : ℤ) - 1) ω.dropLast = 0 ∧
      rhoZ ((L : ℤ) - 1) ω.tail = 0 ∧
      rhoZ ((L : ℤ) - 2) ω.tail.dropLast = 0 ∧
      (∀ j : ℕ, 4 * j + 1 < k → rhoZ ((L : ℤ) - 1 - j) ω = 0) ∧
      (∀ j : ℕ, 4 * j + 2 < k → rhoZ ((L : ℤ) - 2 - j) ω.tail = 0) ∧
      (∀ j : ℕ, 4 * j + 3 < k → rhoZ ((L : ℤ) - 2 - j) ω.dropLast = 0) ∧
      (∀ j : ℕ, 4 * j + 4 < k → rhoZ ((L : ℤ) - 3 - j) ω.tail.dropLast = 0) := by
  have hwalk := walkPairInf_eq_rhoZ ω L (by omega) (by omega)
  dsimp only at hwalk
  have htakeW : ω.take (2 * L) = ω := List.take_of_length_le (by omega)
  have htakeU : ω.take (2 * L - 1) = ω.dropLast := by
    rw [List.dropLast_eq_take, hlen]
  have htakeU_tail : (ω.take (2 * L - 1)).tail = ω.tail.dropLast := by
    rw [htakeU, List.tail_dropLast]
  rw [htakeW, htakeU] at hwalk
  rw [List.tail_dropLast] at hwalk
  rcases hwalk with ⟨hL0, hP0, hL1, hL41, hP41, hL42, hP42, hL43, hP43, hL44, hP44⟩
  have hdiv : ω.length / 2 = L := by omega
  have hev : Even ω.length := ⟨L, by omega⟩
  constructor
  · intro hc
    rcases hc with ⟨_, _, _, hclose⟩
    rw [hdiv] at hclose
    have h0L := (hclose 0 (by omega)).1
    have h0P := (hclose 0 (by omega)).2
    have h1L := (hclose 1 (by omega)).1
    rw [hL0] at h0L
    rw [hP0] at h0P
    rw [hL1] at h1L
    refine ⟨h0L, h0P, h1L, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have h := (hclose (4 * j + 1) hj).2
      rwa [hP41 j] at h
    · intro j hj
      have h := (hclose (4 * j + 2) hj).2
      rwa [hP42 j] at h
    · intro j hj
      have h := (hclose (4 * j + 3) hj).1
      rwa [hL43 j] at h
    · intro j hj
      have h := (hclose (4 * j + 4) hj).1
      rwa [hL44 j] at h
  · rintro ⟨hU0, hWt0, hUt0, h1, h2, h3, h4⟩
    refine ⟨by omega, hev, hnz, ?_⟩
    rw [hdiv]
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact ⟨hL0.trans hU0, hP0.trans hWt0⟩
    · have hL0z : (walkPairInf ω L).1 0 = 0 := hL0.trans hU0
      have hP0z : (walkPairInf ω L).2 0 = 0 := hP0.trans hWt0
      obtain ⟨q, hcase⟩ : ∃ q, i = 4 * q + 1 ∨ i = 4 * q + 2 ∨ i = 4 * q + 3 ∨ i = 4 * q + 4 :=
        ⟨(i - 1) / 4, by omega⟩
      rcases hcase with rfl | rfl | rfl | rfl
      · rw [hL41 q, hP41 q, hP0z, zero_mul, zero_sub, h1 q hi, neg_zero]; exact ⟨rfl, rfl⟩
      · rw [hL42 q, hP42 q, hP0z, zero_mul, zero_sub, h2 q hi, neg_zero]; exact ⟨rfl, rfl⟩
      · rw [hL43 q, hP43 q, hL0z, zero_mul, zero_sub, h3 q hi, neg_zero]; exact ⟨rfl, rfl⟩
      · rw [hL44 q, hP44 q, hL0z, zero_mul, zero_sub, h4 q hi, neg_zero]; exact ⟨rfl, rfl⟩

/-- **XCT Theorem 1 (dimension-pair equivalence on zero-edge circuits, proved via `det M = X^(2L)`):**
for every commutative ring `R`, `s ≥ 1`, and `ω`,
`ZeroEdgeCircuit (4 * s + 1) ω ↔ ZeroEdgeCircuit (4 * s + 2) ω`. -/
theorem zeroEdgeCircuit_4s_plus_1_iff_4s_plus_2 {R : Type*} [CommRing R] {s : ℕ} (hs : 1 ≤ s)
    {ω : List R} :
    ZeroEdgeCircuit (4 * s + 1) ω ↔ ZeroEdgeCircuit (4 * s + 2) ω := by
  constructor
  · intro hc
    have ⟨hlen4, hev, hnz, _⟩ := hc
    rcases hev with ⟨L, hLlen⟩
    have hlen : ω.length = 2 * L := by omega
    have hL2 : 2 ≤ L := by omega
    rw [zeroEdgeCircuit_iff_rhoZ (by omega) hL2 hlen hnz] at hc ⊢
    rcases hc with ⟨hU0, hWt0, hUt0, h1, h2, h3, h4⟩
    refine ⟨hU0, hWt0, hUt0, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjlt : j < s
      · exact h1 j (by omega)
      · have hjs : j = s := by omega
        subst j
        by_cases hneg : (L : ℤ) - 1 - (s : ℤ) < 0
        · exact rhoZ_neg hneg ω
        · -- Extract `rho (L - 1 - s) ω = 0` from coefficient `2 * L - s - 1` of `det M = X^(2*L)`
          have hsL : s + 1 ≤ L := by omega
          set r0 : ℕ := L - 1 - s
          have hr0_eq : ((L : ℤ) - 1 - (s : ℤ)) = (r0 : ℤ) := by omega
          rw [hr0_eq, rhoZ_ofNat]
          set M := continuantMat ω
          have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = X ^ (2 * L) := by
            have hd := continuantMat_det ω
            rw [Matrix.det_fin_two, hlen] at hd
            have heven_pow : (-X : Polynomial R) ^ (2 * L) = X ^ (2 * L) := by
              rw [pow_mul, neg_sq, ← pow_mul]
            exact hd.trans heven_pow
          have hcoeff := congrArg (fun p : Polynomial R => p.coeff (2 * L - s - 1)) hdet
          have hrhs : (X ^ (2 * L) : Polynomial R).coeff (2 * L - s - 1) = 0 := by
            rw [coeff_X_pow]; exact if_neg (by omega)
          rw [hrhs, coeff_sub] at hcoeff
          have hne_w : ω ≠ [] := by intro h; simp [h] at hlen; omega
          have hlen_ge2 : 2 ≤ ω.length := by omega
          have hM00 : ∀ a, (M 0 0).coeff a = rho a ω := fun a => by
            simp [M, continuantMat_00, contPoly_coeff]
          have hM11 : ∀ b, (M 1 1).coeff b = if b = 0 then 0 else rho (b - 1) ω.tail.dropLast := by
            intro b
            simp only [M, continuantMat_11 hlen_ge2]
            cases b with
            | zero => simp
            | succ b => simp [contPoly_coeff]
          have hM01 : ∀ a, (M 0 1).coeff a = if a = 0 then 0 else rho (a - 1) ω.dropLast := by
            intro a
            simp only [M, continuantMat_01 hne_w]
            cases a with
            | zero => simp
            | succ a => simp [contPoly_coeff]
          have hM10 : ∀ b, (M 1 0).coeff b = rho b ω.tail := fun b => by
            simp [M, continuantMat_10 hne_w, contPoly_coeff]
          -- Show `(M 0 1 * M 1 0).coeff (2 * L - s - 1) = 0`
          have hterm2 : (M 0 1 * M 1 0).coeff (2 * L - s - 1) = 0 := by
            rw [coeff_mul]
            apply Finset.sum_eq_zero
            intro x hx
            rw [Finset.mem_antidiagonal] at hx
            by_cases ha : L < x.1
            · rw [hM01, if_neg (by omega),
                rho_eq_zero_of_lt _ _ (by simp [hlen]; omega), zero_mul]
            · have hb_ge : L - s - 1 ≤ x.2 := by omega
              by_cases hb_hi : L - 1 < x.2
              · rw [hM10, rho_eq_zero_of_lt _ _ (by simp [hlen]; omega), mul_zero]
              · by_cases hbe : x.2 = L - 1
                · rw [hM10, hbe]
                  have := hWt0; rw [show (L : ℤ) - 1 = ↑(L - 1) by omega, rhoZ_ofNat] at this
                  rw [this, mul_zero]
                · have hj2 : 4 * (L - 2 - x.2) + 2 < 4 * s + 1 := by omega
                  have hz := h2 (L - 2 - x.2) hj2
                  rw [show (L : ℤ) - 2 - ↑(L - 2 - x.2) = ↑x.2 by omega, rhoZ_ofNat] at hz
                  rw [hM10, hz, mul_zero]
          -- Show `(M 0 0 * M 1 1).coeff (2 * L - s - 1) = rho r0 ω`
          have hterm1 : (M 0 0 * M 1 1).coeff (2 * L - s - 1) = rho r0 ω := by
            rw [coeff_mul]
            have hmem : (r0, L) ∈ Finset.antidiagonal (2 * L - s - 1) := by
              rw [Finset.mem_antidiagonal]; omega
            rw [Finset.sum_eq_single (r0, L)]
            · rw [hM00, hM11, if_neg (by omega)]
              have h1 : rho (L - 1) ω.tail.dropLast = 1 :=
                rho_half_even _ (L - 1) (by simp [hlen]; omega)
              rw [h1, mul_one]
            · intro x hx hne
              rw [Finset.mem_antidiagonal] at hx
              by_cases hb_hi : L < x.2
              · rw [hM11, if_neg (by omega),
                  rho_eq_zero_of_lt _ _ (by simp [hlen]; omega), mul_zero]
              · by_cases ha_hi : L < x.1
                · rw [hM00, rho_eq_zero_of_lt _ _ (by omega), zero_mul]
                · have hb_ne : x.2 ≠ L := by
                    intro heq; apply hne; exact Prod.ext (by omega) heq
                  have hb_lt : x.2 < L := by omega
                  have hb_ge : L - s - 1 ≤ x.2 := by omega
                  by_cases hb0 : x.2 = 0
                  · rw [hM11, hb0]; simp
                  · rw [hM11, show (if x.2 = 0 then 0 else rho (x.2 - 1) ω.tail.dropLast) =
                        rho (x.2 - 1) ω.tail.dropLast by simp [hb0]]
                    by_cases hbm : x.2 = L - 1
                    · rw [hbm, show L - 1 - 1 = L - 2 by omega]
                      have := hUt0; rw [show (L : ℤ) - 2 = ↑(L - 2) by omega, rhoZ_ofNat] at this
                      rw [this, mul_zero]
                    · have hj4 : 4 * (L - 2 - x.2) + 4 < 4 * s + 1 := by omega
                      have hz := h4 (L - 2 - x.2) hj4
                      rw [show (L : ℤ) - 3 - ↑(L - 2 - x.2) = ↑(x.2 - 1) by omega, rhoZ_ofNat] at hz
                      rw [hz, mul_zero]
            · intro hnot; exact absurd hmem hnot
          rw [hterm1, hterm2, sub_zero] at hcoeff
          exact hcoeff
    · intro j hj; exact h2 j (by omega)
    · intro j hj; exact h3 j (by omega)
    · intro j hj; exact h4 j (by omega)
  · rintro ⟨h4, hev, hnz, hclose⟩
    exact ⟨h4, hev, hnz, fun j hj => hclose j (by omega)⟩

/-! ### Part 3: Theorem 7(a) — Twisted Half-Turn Law & Continuant Matrix Criterion -/

/-- Exact `2 × 2` Cayley–Hamilton identity over any commutative ring:
`M * M = (M 0 0 + M 1 1) • M - M.det • 1`. -/
lemma mat2_cayley_hamilton {α : Type*} [CommRing α] (M : Matrix (Fin 2) (Fin 2) α) :
    M * M = (M 0 0 + M 1 1) • M - M.det • (1 : Matrix (Fin 2) (Fin 2) α) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat2_mul_apply, Matrix.det_fin_two] <;> ring

/-- **Sufficiency for strictly periodic tuples `(g, g)`** (`g.length = 2 * s + 3`, `s ≥ 0`):
if `continuantMat g 0 0 + continuantMat g 1 1 = C g.prod`, then `g ++ g` is a zero-edge circuit
of `D(4 * s + 2, R)` (works over ANY commutative ring `R`, including `s = 0, k = 2`!). -/
theorem zeroEdgeCircuit_periodic_of_trace {R : Type*} [CommRing R] {s : ℕ}
    {g : List R} (hlen : g.length = 2 * s + 3) (hnz : ∀ x ∈ g, x ≠ 0)
    (htr : continuantMat g 0 0 + continuantMat g 1 1 = C g.prod) :
    ZeroEdgeCircuit (4 * s + 2) (g ++ g) := by
  have hlen2 : (g ++ g).length = 2 * (2 * s + 3) := by simp [hlen]; omega
  have hnz2 : ∀ x ∈ g ++ g, x ≠ 0 := by
    intro x hx; rcases List.mem_append.1 hx with h | h <;> exact hnz x h
  rw [zeroEdgeCircuit_iff_rhoZ (by omega) (by omega) hlen2 hnz2]
  set M := continuantMat g
  have hdet : M.det = -(X ^ (2 * s + 3)) := by
    rw [continuantMat_det, hlen]
    have hodd : Odd (2 * s + 3) := ⟨s + 1, by omega⟩
    rw [neg_pow, hodd.neg_one_pow, neg_one_mul]
  have hM2 : continuantMat (g ++ g) =
      C g.prod • M + (X : Polynomial R) ^ (2 * s + 3) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial R)) := by
    rw [continuantMat_append, mat2_cayley_hamilton M, htr, hdet, neg_smul, sub_neg_eq_add]
  have hne_g : g ≠ [] := by intro h; simp [h] at hlen
  have hne_gg : g ++ g ≠ [] := by intro h; simp [h] at hlen2
  have hlen_g2 : 2 ≤ g.length := by omega
  have hlen_gg2 : 2 ≤ (g ++ g).length := by omega
  have hM2_00 : ∀ r, (continuantMat (g ++ g) 0 0).coeff r =
      g.prod * (M 0 0).coeff r + (if r = 2 * s + 3 then 1 else 0) := by
    intro r
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial R) => (A 0 0).coeff r) hM2
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      coeff_add, coeff_C_mul, mul_one, coeff_X_pow] at h
    exact h
  have hM2_01 : ∀ r, (continuantMat (g ++ g) 0 1).coeff r = g.prod * (M 0 1).coeff r := by
    intro r
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial R) => (A 0 1).coeff r) hM2
    simp [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h
    exact h
  have hM2_10 : ∀ r, (continuantMat (g ++ g) 1 0).coeff r = g.prod * (M 1 0).coeff r := by
    intro r
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial R) => (A 1 0).coeff r) hM2
    simp [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h
    exact h
  have hM2_11 : ∀ r, (continuantMat (g ++ g) 1 1).coeff r =
      g.prod * (M 1 1).coeff r + (if r = 2 * s + 3 then 1 else 0) := by
    intro r
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial R) => (A 1 1).coeff r) hM2
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      coeff_add, coeff_C_mul, mul_one, coeff_X_pow] at h
    exact h
  have hrho_gg : ∀ r, s + 2 ≤ r → r ≤ 2 * s + 2 → rho r (g ++ g) = 0 := by
    intro r hr1 hr2
    have h := hM2_00 r
    dsimp only [M] at h
    rw [continuantMat_00, contPoly_coeff, continuantMat_00, contPoly_coeff] at h
    simp only [show r ≠ 2 * s + 3 by omega, ↓reduceIte, add_zero,
      rho_eq_zero_of_lt g r (by omega), mul_zero] at h
    exact h
  have hrho_dl : ∀ r, s + 2 ≤ r → r ≤ 2 * s + 2 → rho r (g ++ g).dropLast = 0 := by
    intro r hr1 hr2
    have h := hM2_01 (r + 1)
    dsimp only [M] at h
    rw [continuantMat_01 hne_gg, continuantMat_01 hne_g, coeff_X_mul, coeff_X_mul,
      contPoly_coeff, contPoly_coeff, rho_eq_zero_of_lt g.dropLast r (by simp [hlen]; omega),
      mul_zero] at h
    exact h
  have hrho_tl : ∀ r, s + 2 ≤ r → r ≤ 2 * s + 2 → rho r (g ++ g).tail = 0 := by
    intro r hr1 hr2
    have h := hM2_10 r
    dsimp only [M] at h
    rw [continuantMat_10 hne_gg, continuantMat_10 hne_g, contPoly_coeff, contPoly_coeff,
      rho_eq_zero_of_lt g.tail r (by simp [hlen]; omega), mul_zero] at h
    exact h
  have hrho_tdl : ∀ r, s + 1 ≤ r → r ≤ 2 * s + 1 → rho r (g ++ g).tail.dropLast = 0 := by
    intro r hr1 hr2
    have h := hM2_11 (r + 1)
    dsimp only [M] at h
    rw [continuantMat_11 hlen_gg2, continuantMat_11 hlen_g2, coeff_X_mul, coeff_X_mul,
      contPoly_coeff, contPoly_coeff] at h
    simp only [show r + 1 ≠ 2 * s + 3 by omega, ↓reduceIte, add_zero,
      rho_eq_zero_of_lt g.tail.dropLast r (by simp [hlen]; omega), mul_zero] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ((2 * s + 3 : ℕ) : ℤ) - 1 = ↑(2 * s + 2) by omega, rhoZ_ofNat]
    exact hrho_dl (2 * s + 2) (by omega) le_rfl
  · rw [show ((2 * s + 3 : ℕ) : ℤ) - 1 = ↑(2 * s + 2) by omega, rhoZ_ofNat]
    exact hrho_tl (2 * s + 2) (by omega) le_rfl
  · rw [show ((2 * s + 3 : ℕ) : ℤ) - 2 = ↑(2 * s + 1) by omega, rhoZ_ofNat]
    exact hrho_tdl (2 * s + 1) (by omega) le_rfl
  · intro j hj
    rw [show ((2 * s + 3 : ℕ) : ℤ) - 1 - j = ↑(2 * s + 2 - j) by omega, rhoZ_ofNat]
    exact hrho_gg (2 * s + 2 - j) (by omega) (by omega)
  · intro j hj
    rw [show ((2 * s + 3 : ℕ) : ℤ) - 2 - j = ↑(2 * s + 1 - j) by omega, rhoZ_ofNat]
    exact hrho_tl (2 * s + 1 - j) (by omega) (by omega)
  · intro j hj
    rw [show ((2 * s + 3 : ℕ) : ℤ) - 2 - j = ↑(2 * s + 1 - j) by omega, rhoZ_ofNat]
    exact hrho_dl (2 * s + 1 - j) (by omega) (by omega)
  · intro j hj
    rw [show ((2 * s + 3 : ℕ) : ℤ) - 3 - j = ↑(2 * s - j) by omega, rhoZ_ofNat]
    exact hrho_tdl (2 * s - j) (by omega) (by omega)

/-- Sublist slice `ω[a..b)` (0-based half-open `[a, b)`, length `b - a`). -/
def subList {R : Type*} (ω : List R) (a b : ℕ) : List R :=
  (ω.drop a).take (b - a)

lemma subList_length {R : Type*} (ω : List R) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ ω.length) :
    (subList ω a b).length = b - a := by
  simp only [subList, List.length_take, List.length_drop]
  omega

lemma subList_cons_left {R : Type*} (ω : List R) {a b : ℕ} (hab : a < b) (hb : b ≤ ω.length) :
    subList ω a b = ω[a]'(by omega) :: subList ω (a + 1) b := by
  simp only [subList]
  have hdrop : ω.drop a = ω[a]'(by omega) :: ω.drop (a + 1) := List.drop_eq_getElem_cons (by omega)
  rw [hdrop, show b - a = (b - (a + 1)) + 1 by omega, List.take_succ_cons]

lemma subList_append_right {R : Type*} (ω : List R) {a b : ℕ} (hab : a < b) (hb : b ≤ ω.length) :
    subList ω a b = subList ω a (b - 1) ++ [ω[b - 1]'(by omega)] := by
  simp only [subList]
  have hlt : b - 1 - a < (ω.drop a).length := by simp; omega
  have htake := List.take_succ_eq_append_getElem hlt
  have hidx : ω[a + (b - 1 - a)]'(by omega) = ω[b - 1]'(by omega) := by congr 1; omega
  rw [show b - 1 - a + 1 = b - a by omega, List.getElem_drop, hidx] at htake
  exact htake

lemma subList_append_right_succ {R : Type*} (ω : List R) {a b : ℕ} (hab : a ≤ b) (hb : b < ω.length) :
    subList ω a (b + 1) = subList ω a b ++ [ω[b]'hb] := by
  have h := subList_append_right ω (a := a) (b := b + 1) (by omega) (by omega)
  simpa using h

lemma subList_dropLast {R : Type*} (ω : List R) {a b : ℕ} (hab : a < b) (hb : b ≤ ω.length) :
    (subList ω a b).dropLast = subList ω a (b - 1) := by
  rw [subList_append_right ω hab hb, dropLast_append_one]

/-- Left-endpoint cancellation for `rho` over an integral domain: if `rho r (slice a b) = 0` and
`rho r (slice (a+1) b) = 0` (`a + 2 ≤ b`), then `rho (r - 1) (slice (a+2) b) = 0`. -/
lemma rho_cancel_left {R : Type*} [CommRing R] {ω : List R} {a b r : ℕ}
    (hab : a + 2 ≤ b) (hb : b ≤ ω.length) (hr : 1 ≤ r)
    (h1 : rho r (subList ω a b) = 0) (h2 : rho r (subList ω (a + 1) b) = 0) :
    rho (r - 1) (subList ω (a + 2) b) = 0 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [subList_cons_left ω (by omega) hb, subList_cons_left ω (by omega) hb] at h1
  rw [subList_cons_left ω (by omega) hb] at h2
  simp only [rho] at h1
  rw [h2, mul_zero, zero_add] at h1
  simpa using h1

/-- Right-endpoint cancellation for `rho`: if `rho r (slice a b) = 0` and
`rho r (slice a (b-1)) = 0` (`a + 2 ≤ b`), then `rho (r - 1) (slice a (b-2)) = 0`. -/
lemma rho_cancel_right {R : Type*} [CommRing R] {ω : List R} {a b r : ℕ}
    (hab : a + 2 ≤ b) (hb : b ≤ ω.length) (hr : 1 ≤ r)
    (h1 : rho r (subList ω a b) = 0) (h2 : rho r (subList ω a (b - 1)) = 0) :
    rho (r - 1) (subList ω a (b - 2)) = 0 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hne : subList ω a (b - 1) ≠ [] := by
    intro h; have := congrArg List.length h
    rw [subList_length ω (by omega) (by omega)] at this; simp at this; omega
  rw [subList_append_right ω (by omega) hb, rho_append_singleton_succ hne, h2, mul_zero, zero_add,
    subList_dropLast ω (by omega) (by omega), show b - 1 - 1 = b - 2 by omega] at h1
  simpa using h1

/-- Key `rho 1` adjacent-shift identity (Eq. (12) of the companion paper):
`ω[m+n+1] * rho 1 (ω[m..m+n+1)) - ω[m] * rho 1 (ω[m+1..m+n+2)) =
 (ω[m+n] * ω[m+n+1] - ω[m] * ω[m+1]) * (ω[m+2..m+n)).prod`. -/
lemma rho_one_adj_shift {R : Type*} [CommRing R] {ω : List R} {m n : ℕ}
    (hn : 3 ≤ n) (hbound : m + n + 2 ≤ ω.length) :
    ω[m + n + 1]'(by omega) * rho 1 (subList ω m (m + n + 1)) -
      ω[m]'(by omega) * rho 1 (subList ω (m + 1) (m + n + 2)) =
      (ω[m + n]'(by omega) * ω[m + n + 1]'(by omega) -
        ω[m]'(by omega) * ω[m + 1]'(by omega)) * (subList ω (m + 2) (m + n)).prod := by
  -- Expand left end of `subList ω m (m + n + 1)`
  have hL : rho 1 (subList ω m (m + n + 1)) =
      ω[m]'(by omega) * rho 1 (subList ω (m + 1) (m + n + 1)) +
        (subList ω (m + 2) (m + n + 1)).prod := by
    rw [subList_cons_left ω (by omega) (by omega),
      subList_cons_left ω (by omega) (by omega), rho_cons_cons,
      ← subList_cons_left ω (by omega) (by omega), rho_zero]
  -- Expand right end of `subList ω (m + 1) (m + n + 2)`
  have hne : subList ω (m + 1) (m + n + 1) ≠ [] := by
    intro h; have := congrArg List.length h
    rw [subList_length ω (by omega) (by omega)] at this; simp at this; omega
  have hR : rho 1 (subList ω (m + 1) (m + n + 2)) =
      ω[m + n + 1]'(by omega) * rho 1 (subList ω (m + 1) (m + n + 1)) +
        (subList ω (m + 1) (m + n)).prod := by
    rw [show m + n + 2 = (m + n + 1) + 1 by omega,
      subList_append_right_succ ω (by omega) (by omega),
      rho_append_singleton_succ hne,
      subList_dropLast ω (by omega) (by omega),
      show m + n + 1 - 1 = m + n by omega, rho_zero]
  have hp1 : (subList ω (m + 2) (m + n + 1)).prod =
      (subList ω (m + 2) (m + n)).prod * ω[m + n]'(by omega) := by
    rw [subList_append_right_succ ω (by omega) (by omega), List.prod_append, List.prod_singleton]
  have hp2 : (subList ω (m + 1) (m + n)).prod =
      ω[m + 1]'(by omega) * (subList ω (m + 2) (m + n)).prod := by
    rw [subList_cons_left ω (by omega) (by omega), List.prod_cons]
  rw [hL, hR, hp1, hp2]; ring

/-- **Box-propagation lemma (`lem:box-propagation`, necessity direction)**:
if `ω` (`ω.length = 4 * s + 6`, `s ≥ 1`) is a zero-edge circuit of `D(4 * s + 2, R)`, then
`rho 1 (subList ω m (m + 2*s + 4)) = 0` for all `0 ≤ m ≤ 2 * s + 2`. -/
lemma box_propagation_rho1 {R : Type*} [CommRing R] {s : ℕ} (hs : 1 ≤ s)
    {ω : List R} (hlen : ω.length = 4 * s + 6) (hc : ZeroEdgeCircuit (4 * s + 2) ω) :
    ∀ m, m ≤ 2 * s + 2 → rho 1 (subList ω m (m + 2 * s + 4)) = 0 := by
  have hnz := hc.2.2.1
  have hL : 2 ≤ 2 * s + 3 := by omega
  rw [zeroEdgeCircuit_iff_rhoZ (by omega) hL (by omega : ω.length = 2 * (2 * s + 3)) hnz] at hc
  rcases hc with ⟨hU0, hWt0, hUt0, h1, h2, h3, h4⟩
  -- Unpack Eq. (10) in `subList` notation (0-based `[0, 4s+6)`, `[0, 4s+5)`, `[1, 4s+6)`, `[1, 4s+5)`)
  have hsub00 : subList ω 0 (4 * s + 6) = ω := by
    simp [subList, List.take_of_length_le (by omega : ω.length ≤ 4 * s + 6)]
  have hsub01 : subList ω 0 (4 * s + 5) = ω.dropLast := by
    simp [subList, List.dropLast_eq_take, hlen]
  have hsub10 : subList ω 1 (4 * s + 6) = ω.tail := by
    simp only [subList, List.drop_one]
    exact List.take_of_length_le (by simp [hlen])
  have hsub11 : subList ω 1 (4 * s + 5) = ω.tail.dropLast := by
    simp only [subList, List.drop_one, List.dropLast_eq_take]
    congr 1; simp [hlen]
  have hEq00 : ∀ r, s + 2 ≤ r → r ≤ 2 * s + 2 → rho r (subList ω 0 (4 * s + 6)) = 0 := by
    intro r hr1 hr2
    have h := h1 (2 * s + 2 - r) (by omega)
    rw [show ((2 * s + 3 : ℕ) : ℤ) - 1 - ↑(2 * s + 2 - r) = ↑r by omega, rhoZ_ofNat] at h
    rwa [hsub00]
  have hEq01 : ∀ r, s + 2 ≤ r → r ≤ 2 * s + 2 → rho r (subList ω 0 (4 * s + 5)) = 0 := by
    intro r hr1 hr2
    rw [hsub01]
    by_cases htop : r = 2 * s + 2
    · subst htop
      rw [show ((2 * s + 3 : ℕ) : ℤ) - 1 = ↑(2 * s + 2) by omega, rhoZ_ofNat] at hU0
      exact hU0
    · have h := h3 (2 * s + 1 - r) (by omega)
      rw [show ((2 * s + 3 : ℕ) : ℤ) - 2 - ↑(2 * s + 1 - r) = ↑r by omega, rhoZ_ofNat] at h
      exact h
  have hEq10 : ∀ r, s + 2 ≤ r → r ≤ 2 * s + 2 → rho r (subList ω 1 (4 * s + 6)) = 0 := by
    intro r hr1 hr2
    rw [hsub10]
    by_cases htop : r = 2 * s + 2
    · subst htop
      rw [show ((2 * s + 3 : ℕ) : ℤ) - 1 = ↑(2 * s + 2) by omega, rhoZ_ofNat] at hWt0
      exact hWt0
    · have h := h2 (2 * s + 1 - r) (by omega)
      rw [show ((2 * s + 3 : ℕ) : ℤ) - 2 - ↑(2 * s + 1 - r) = ↑r by omega, rhoZ_ofNat] at h
      exact h
  have hEq11 : ∀ r, s + 1 ≤ r → r ≤ 2 * s + 1 → rho r (subList ω 1 (4 * s + 5)) = 0 := by
    intro r hr1 hr2
    rw [hsub11]
    by_cases htop : r = 2 * s + 1
    · subst htop
      rw [show ((2 * s + 3 : ℕ) : ℤ) - 2 = ↑(2 * s + 1) by omega, rhoZ_ofNat] at hUt0
      exact hUt0
    · have h := h4 (2 * s - r) (by omega)
      rw [show ((2 * s + 3 : ℕ) : ℤ) - 3 - ↑(2 * s - r) = ↑r by omega, rhoZ_ofNat] at h
      exact h
  -- Phase 1: `t = 0..s`, `rho (2s + 2 - t)` vanishes on `{(i, j + 4s + 5 - t) : 0 ≤ i ≤ j ≤ t + 1}`
  have hPhase1 : ∀ t, t ≤ s → ∀ i j, i ≤ j → j ≤ t + 1 →
      rho (2 * s + 2 - t) (subList ω i (j + 4 * s + 5 - t)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ i j hij hj1
      have hcases : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hEq01 (2 * s + 2) (by omega) le_rfl
      · rw [Nat.sub_zero, show 1 + 4 * s + 5 - 0 = 4 * s + 6 by omega]
        exact hEq00 (2 * s + 2) (by omega) le_rfl
      · rw [Nat.sub_zero, show 1 + 4 * s + 5 - 0 = 4 * s + 6 by omega]
        exact hEq10 (2 * s + 2) (by omega) le_rfl
    | succ t ih =>
      intro ht i j hij hj_le
      have hprev := ih (by omega)
      by_cases hi2 : 2 ≤ i
      · have h1 := hprev (i - 2) (j - 1) (by omega) (by omega)
        have h2 : rho (2 * s + 2 - t) (subList ω (i - 2 + 1) (j - 1 + 4 * s + 5 - t)) = 0 := by
          rw [show i - 2 + 1 = i - 1 by omega]; exact hprev (i - 1) (j - 1) (by omega) (by omega)
        have hres := rho_cancel_left (ω := ω) (a := i - 2) (b := j - 1 + 4 * s + 5 - t)
          (r := 2 * s + 2 - t) (by omega) (by omega) (by omega) h1 h2
        rw [show 2 * s + 2 - t - 1 = 2 * s + 2 - (t + 1) by omega,
          show i - 2 + 2 = i by omega,
          show j - 1 + 4 * s + 5 - t = j + 4 * s + 5 - (t + 1) by omega] at hres
        exact hres
      · by_cases hj_lo : j ≤ t
        · have h1 := hprev i (j + 1) (by omega) (by omega)
          have h2 : rho (2 * s + 2 - t) (subList ω i (j + 1 + 4 * s + 5 - t - 1)) = 0 := by
            rw [show j + 1 + 4 * s + 5 - t - 1 = j + 4 * s + 5 - t by omega]
            exact hprev i j (by omega) (by omega)
          have hres := rho_cancel_right (ω := ω) (a := i) (b := j + 1 + 4 * s + 5 - t)
            (r := 2 * s + 2 - t) (by omega) (by omega) (by omega) h1 h2
          rw [show 2 * s + 2 - t - 1 = 2 * s + 2 - (t + 1) by omega,
            show j + 1 + 4 * s + 5 - t - 2 = j + 4 * s + 5 - (t + 1) by omega] at hres
          exact hres
        · -- The 4 boundary corners `i ∈ {0, 1}, j ∈ {t+1, t+2}`
          have hcorners : (i = 0 ∧ j = t + 1) ∨ (i = 0 ∧ j = t + 2) ∨
              (i = 1 ∧ j = t + 1) ∨ (i = 1 ∧ j = t + 2) := by omega
          rcases hcorners with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [show t + 1 + 4 * s + 5 - (t + 1) = 4 * s + 5 by omega]
            exact hEq01 (2 * s + 2 - (t + 1)) (by omega) (by omega)
          · rw [show t + 2 + 4 * s + 5 - (t + 1) = 4 * s + 6 by omega]
            exact hEq00 (2 * s + 2 - (t + 1)) (by omega) (by omega)
          · rw [show t + 1 + 4 * s + 5 - (t + 1) = 4 * s + 5 by omega]
            exact hEq11 (2 * s + 2 - (t + 1)) (by omega) (by omega)
          · rw [show t + 2 + 4 * s + 5 - (t + 1) = 4 * s + 6 by omega]
            exact hEq10 (2 * s + 2 - (t + 1)) (by omega) (by omega)
  -- Phase 2: `u = 0..s`, `rho (s + 1 - u)` vanishes on `Upsilon_{s+2+u, 2+2u}` shifted by `3s + 4 - u`
  have hPhase2 : ∀ u, u ≤ s → ∀ i j,
      ((i < 2 + 2 * u ∧ i ≤ j ∧ j - i ≤ s - u) ∨ (2 + 2 * u ≤ i ∧ i ≤ j ∧ j ≤ s + 2 + u)) →
      rho (s + 1 - u) (subList ω i (j + 3 * s + 4 - u)) = 0 := by
    intro u
    induction u with
    | zero =>
      intro _ i j hmem
      have hp := hPhase1 s le_rfl
      by_cases hi2 : 2 ≤ i
      · have h1 := hp (i - 2) (j - 1) (by omega) (by omega)
        have h2 : rho (2 * s + 2 - s) (subList ω (i - 2 + 1) (j - 1 + 4 * s + 5 - s)) = 0 := by
          rw [show i - 2 + 1 = i - 1 by omega]; exact hp (i - 1) (j - 1) (by omega) (by omega)
        have hres := rho_cancel_left (ω := ω) (a := i - 2) (b := j - 1 + 4 * s + 5 - s)
          (r := 2 * s + 2 - s) (by omega) (by omega) (by omega) h1 h2
        rw [show 2 * s + 2 - s - 1 = s + 1 - 0 by omega,
          show i - 2 + 2 = i by omega,
          show j - 1 + 4 * s + 5 - s = j + 3 * s + 4 - 0 by omega] at hres
        exact hres
      · by_cases hj_lo : j ≤ s
        · have h1 := hp i (j + 1) (by omega) (by omega)
          have h2 : rho (2 * s + 2 - s) (subList ω i (j + 1 + 4 * s + 5 - s - 1)) = 0 := by
            rw [show j + 1 + 4 * s + 5 - s - 1 = j + 4 * s + 5 - s by omega]
            exact hp i j (by omega) (by omega)
          have hres := rho_cancel_right (ω := ω) (a := i) (b := j + 1 + 4 * s + 5 - s)
            (r := 2 * s + 2 - s) (by omega) (by omega) (by omega) h1 h2
          rw [show 2 * s + 2 - s - 1 = s + 1 - 0 by omega,
            show j + 1 + 4 * s + 5 - s - 2 = j + 3 * s + 4 - 0 by omega] at hres
          exact hres
        · -- The single extra corner `(i, j) = (1, s + 1)` → `(1, 4s + 5)` at `r = s + 1`!
          have hij_eq : i = 1 ∧ j = s + 1 := by omega
          rcases hij_eq with ⟨rfl, rfl⟩
          rw [show s + 1 - 0 = s + 1 by omega, show s + 1 + 3 * s + 4 - 0 = 4 * s + 5 by omega]
          exact hEq11 (s + 1) le_rfl (by omega)
    | succ u ih =>
      intro hu i j hmem
      have hprev := ih (by omega)
      by_cases hi2 : 2 ≤ i
      · have hm1 : ((i - 2 < 2 + 2 * u ∧ i - 2 ≤ j - 1 ∧ j - 1 - (i - 2) ≤ s - u) ∨
            (2 + 2 * u ≤ i - 2 ∧ i - 2 ≤ j - 1 ∧ j - 1 ≤ s + 2 + u)) := by omega
        have hm2 : ((i - 1 < 2 + 2 * u ∧ i - 1 ≤ j - 1 ∧ j - 1 - (i - 1) ≤ s - u) ∨
            (2 + 2 * u ≤ i - 1 ∧ i - 1 ≤ j - 1 ∧ j - 1 ≤ s + 2 + u)) := by omega
        have h1 := hprev (i - 2) (j - 1) hm1
        have h2 : rho (s + 1 - u) (subList ω (i - 2 + 1) (j - 1 + 3 * s + 4 - u)) = 0 := by
          rw [show i - 2 + 1 = i - 1 by omega]; exact hprev (i - 1) (j - 1) hm2
        have hres := rho_cancel_left (ω := ω) (a := i - 2) (b := j - 1 + 3 * s + 4 - u)
          (r := s + 1 - u) (by omega) (by omega) (by omega) h1 h2
        rw [show s + 1 - u - 1 = s + 1 - (u + 1) by omega,
          show i - 2 + 2 = i by omega,
          show j - 1 + 3 * s + 4 - u = j + 3 * s + 4 - (u + 1) by omega] at hres
        exact hres
      · have hm1 : ((i < 2 + 2 * u ∧ i ≤ j + 1 ∧ j + 1 - i ≤ s - u) ∨
            (2 + 2 * u ≤ i ∧ i ≤ j + 1 ∧ j + 1 ≤ s + 2 + u)) := by omega
        have hm2 : ((i < 2 + 2 * u ∧ i ≤ j ∧ j - i ≤ s - u) ∨
            (2 + 2 * u ≤ i ∧ i ≤ j ∧ j ≤ s + 2 + u)) := by omega
        have h1 := hprev i (j + 1) hm1
        have h2 : rho (s + 1 - u) (subList ω i (j + 1 + 3 * s + 4 - u - 1)) = 0 := by
          rw [show j + 1 + 3 * s + 4 - u - 1 = j + 3 * s + 4 - u by omega]
          exact hprev i j hm2
        have hres := rho_cancel_right (ω := ω) (a := i) (b := j + 1 + 3 * s + 4 - u)
          (r := s + 1 - u) (by omega) (by omega) (by omega) h1 h2
        rw [show s + 1 - u - 1 = s + 1 - (u + 1) by omega,
          show j + 1 + 3 * s + 4 - u - 2 = j + 3 * s + 4 - (u + 1) by omega] at hres
        exact hres
  -- Evaluate Phase 2 at `u = s` (`i = j = m`)
  intro m hm
  have h := hPhase2 s le_rfl m m (by omega)
  rw [show s + 1 - s = 1 by omega, show m + 3 * s + 4 - s = m + 2 * s + 4 by omega] at h
  exact h

/-- Scaling by `(A, B)` preserves `ZeroEdgeCircuit k` over any integral domain `R` when `A ≠ 0`
and `B ≠ 0`. -/
lemma zeroEdgeCircuit_scaleAlt_iff {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} (hk : 2 ≤ k) {A B : R} (hA : A ≠ 0) (hB : B ≠ 0) {ω : List R}
    (hlen4 : 4 ≤ ω.length) (hev : Even ω.length) (hnz : ∀ x ∈ ω, x ≠ 0) :
    ZeroEdgeCircuit k (scaleAlt A B ω) ↔ ZeroEdgeCircuit k ω := by
  rcases hev with ⟨L, hLlen⟩
  have hlen : ω.length = 2 * L := by omega
  have hlenS : (scaleAlt A B ω).length = 2 * L := by rw [scaleAlt_length, hlen]
  have hnzS : ∀ x ∈ scaleAlt A B ω, x ≠ 0 := by
    have hgen : ∀ (a b : R) (w : List R), a ≠ 0 → b ≠ 0 → (∀ x ∈ w, x ≠ 0) →
        ∀ x ∈ scaleAlt a b w, x ≠ 0 := by
      intro a b w ha hb hw
      induction w generalizing a b with
      | nil => intro x hx; simp [scaleAlt] at hx
      | cons y rest ih =>
        rw [scaleAlt_cons]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hmem
        · exact mul_ne_zero ha (hw y (List.mem_cons_self ..))
        · exact ih b a hb ha (fun z hz => hw z (List.mem_cons_of_mem _ hz)) x hmem
    exact hgen A B ω hA hB hnz
  have hL2 : 2 ≤ L := by omega
  rw [zeroEdgeCircuit_iff_rhoZ hk hL2 hlenS hnzS, zeroEdgeCircuit_iff_rhoZ hk hL2 hlen hnz]
  have hscale_iff : ∀ (a b : R) (w : List R) (r : ℤ), a ≠ 0 → b ≠ 0 →
      (rhoZ r (scaleAlt a b w) = 0 ↔ rhoZ r w = 0) := by
    intro a b w r ha hb
    by_cases hneg : r < 0
    · simp [rhoZ, hneg]
    · simp only [rhoZ, hneg, ↓reduceIte]
      rw [rho_scaleAlt w.length w a b r.toNat rfl]
      split_ifs
      · exact ⟨fun h => (mul_eq_zero.1 h).resolve_left
            (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)),
          fun h => by rw [h, mul_zero]⟩
      · exact ⟨fun h => (mul_eq_zero.1 h).resolve_left
            (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)),
          fun h => by rw [h, mul_zero]⟩
  simp only [scaleAlt_dropLast, scaleAlt_tail]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩
    exact ⟨(hscale_iff A B _ _ hA hB).1 a1, (hscale_iff B A _ _ hB hA).1 a2,
      (hscale_iff B A _ _ hB hA).1 a3,
      fun j hj => (hscale_iff A B _ _ hA hB).1 (a4 j hj),
      fun j hj => (hscale_iff B A _ _ hB hA).1 (a5 j hj),
      fun j hj => (hscale_iff A B _ _ hA hB).1 (a6 j hj),
      fun j hj => (hscale_iff B A _ _ hB hA).1 (a7 j hj)⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩
    exact ⟨(hscale_iff A B _ _ hA hB).2 a1, (hscale_iff B A _ _ hB hA).2 a2,
      (hscale_iff B A _ _ hB hA).2 a3,
      fun j hj => (hscale_iff A B _ _ hA hB).2 (a4 j hj),
      fun j hj => (hscale_iff B A _ _ hB hA).2 (a5 j hj),
      fun j hj => (hscale_iff A B _ _ hA hB).2 (a6 j hj),
      fun j hj => (hscale_iff B A _ _ hB hA).2 (a7 j hj)⟩

/-- Helper: equivalence between the `A/B`-twisted trace equation on `g` and the untwisted trace
equation on `g̃ = scaleAlt A B g` (for `g.length = 2 * s + 3`, `A ≠ 0`, `B ≠ 0` in an integral domain). -/
lemma trace_scaleAlt_iff {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}
    {g : List R} (hlen : g.length = 2 * s + 3) {A B : R} (hA : A ≠ 0) (hB : B ≠ 0) :
    C A * continuantMat g 0 0 + C B * continuantMat g 1 1 = C (A * g.prod) ↔
      continuantMat (scaleAlt A B g) 0 0 + continuantMat (scaleAlt A B g) 1 1 =
        C (scaleAlt A B g).prod := by
  have hlenS : (scaleAlt A B g).length = 2 * s + 3 := by rw [scaleAlt_length, hlen]
  have hg2 : 2 ≤ g.length := by omega
  have hgS2 : 2 ≤ (scaleAlt A B g).length := by omega
  have hno : ¬ Even (2 * s + 3) := by intro ⟨m, hm⟩; omega
  have hno_tdl : ¬ Even (2 * s + 1) := by intro ⟨m, hm⟩; omega
  have htdl_len : g.tail.dropLast.length = 2 * s + 1 := by simp [hlen]
  -- Helper: coefficient-by-coefficient scaling relation
  have hcoeff_rel : ∀ r : ℕ, 1 ≤ r →
      (continuantMat (scaleAlt A B g) 0 0 + continuantMat (scaleAlt A B g) 1 1).coeff r =
        A ^ (s + 1 - r) * B ^ (s + 1 - r) *
          (C A * continuantMat g 0 0 + C B * continuantMat g 1 1).coeff r := by
    intro r hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [coeff_add, coeff_C_mul, continuantMat_00, continuantMat_11 hg2,
      continuantMat_11 hgS2, coeff_X_mul, contPoly_coeff, scaleAlt_tail, scaleAlt_dropLast]
    by_cases hhi : s + 1 < r' + 1
    · rw [rho_eq_zero_of_lt (scaleAlt A B g) (r' + 1) (by omega),
        rho_eq_zero_of_lt (scaleAlt B A g.tail.dropLast) r' (by rw [scaleAlt_length, htdl_len]; omega),
        rho_eq_zero_of_lt g (r' + 1) (by omega),
        rho_eq_zero_of_lt g.tail.dropLast r' (by omega)]
      ring
    · rw [rho_scaleAlt (2 * s + 3) g A B (r' + 1) hlen,
        rho_scaleAlt (2 * s + 1) g.tail.dropLast B A r' htdl_len]
      simp only [hno, hno_tdl, ↓reduceIte]
      have hd1 : (2 * s + 3) / 2 = s + 1 := by omega
      have hd2 : (2 * s + 1) / 2 = s := by omega
      rw [hd1, hd2]
      have h1 : s + 1 + 1 - (r' + 1) = (s + 1 - (r' + 1)) + 1 := by omega
      have h2 : s + 1 - r' = (s + 1 - (r' + 1)) + 1 := by omega
      have h3 : s - r' = s + 1 - (r' + 1) := by omega
      rw [h1, h2, h3, pow_succ', pow_succ']; ring
  constructor
  · intro h
    ext r
    cases r with
    | zero =>
      simp [continuantMat_00, continuantMat_11 hgS2, contPoly_coeff, rho_zero]
    | succ r =>
      rw [hcoeff_rel (r + 1) (by omega), h, coeff_C, coeff_C]
      simp [Nat.succ_ne_zero r]
  · intro h
    ext r
    cases r with
    | zero =>
      simp [continuantMat_00, continuantMat_11 hg2, contPoly_coeff, rho_zero]
    | succ r =>
      have h0 : (continuantMat (scaleAlt A B g) 0 0 + continuantMat (scaleAlt A B g) 1 1).coeff (r + 1) = 0 := by
        rw [h, coeff_C]; simp [Nat.succ_ne_zero r]
      rw [hcoeff_rel (r + 1) (by omega)] at h0
      rw [coeff_C]; simp only [Nat.succ_ne_zero r, ↓reduceIte]
      exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB))

/-- **Theorem 7(a) of the companion paper (Twisted half-turn law & `2 × 2` continuant criterion):**
over any integral domain `R`, for `s ≥ 1`, `n = 2 * s + 3`, and any nonzero tuple `ω` of length
`2 * n = 4 * s + 6`, `ω` is a zero-edge circuit of `D(4 * s + 1, R)` — equivalently of
`D(4 * s + 2, R)` — if and only if there exist nonzero `A, B : R` (twist `λ = A / B`) such that
`ω` satisfies the twisted half-turn symmetry and the `2 × 2` continuant matrix identity
`C A * M(g) 0 0 + C B * M(g) 1 1 = C (A * g.prod)` where `g = ω.take n`. -/
theorem half_turn_criterion {R : Type*} [CommRing R] [IsDomain R] {s : ℕ} (hs : 1 ≤ s)
    {ω : List R} (hlen : ω.length = 4 * s + 6) (hnz : ∀ x ∈ ω, x ≠ 0) :
    ZeroEdgeCircuit (4 * s + 2) ω ↔
      ∃ A B : R, A ≠ 0 ∧ B ≠ 0 ∧
        (∀ j, j < 2 * s + 3 →
          if Even j then
            B * ω.getD (j + (2 * s + 3)) 0 = A * ω.getD j 0
          else
            A * ω.getD (j + (2 * s + 3)) 0 = B * ω.getD j 0) ∧
        C A * continuantMat (ω.take (2 * s + 3)) 0 0 +
          C B * continuantMat (ω.take (2 * s + 3)) 1 1 =
          C (A * (ω.take (2 * s + 3)).prod) := by
  set n := 2 * s + 3 with hn_def
  set g := ω.take n
  have hg_len : g.length = n := by simp [g, hlen]; omega
  have hg_nz : ∀ x ∈ g, x ≠ 0 := fun x hx => hnz x (List.mem_of_mem_take hx)
  have hscale_periodic : ∀ (A B : R),
      (∀ j, j < n → if Even j then B * ω.getD (j + n) 0 = A * ω.getD j 0
        else A * ω.getD (j + n) 0 = B * ω.getD j 0) →
      scaleAlt A B ω = scaleAlt A B g ++ scaleAlt A B g := by
    intro A B hht
    have hsplit : ω = g ++ ω.drop n := (List.take_append_drop n ω).symm
    have hodd_g : Odd g.length := ⟨s + 1, by omega⟩
    conv_lhs => rw [hsplit, scaleAlt_append_odd A B g (ω.drop n) hodd_g]
    congr 1
    apply List.ext_getElem
    · simp [scaleAlt_length, hlen, hg_len]; omega
    · intro j hj1 hj2
      have hjn : j < n := by rw [scaleAlt_length, hg_len] at hj2; exact hj2
      have hget : ∀ (a b : R) (w : List R) (i : ℕ) (hi : i < (scaleAlt a b w).length),
          (scaleAlt a b w)[i]'hi =
            (if Even i then a else b) * w[i]'(by rwa [scaleAlt_length] at hi) := by
        intro a b w
        induction w generalizing a b with
        | nil => intro i hi; simp [scaleAlt] at hi
        | cons x rest ih =>
          intro i hi
          cases i with
          | zero => simp [scaleAlt_cons]
          | succ i =>
            have hpar : Even (i + 1) ↔ ¬ Even i := by
              constructor
              · rintro ⟨m, hm⟩ ⟨m', hm'⟩; omega
              · intro hno; rcases Nat.not_even_iff_odd.1 hno with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
            simp only [scaleAlt_cons, List.getElem_cons_succ]
            rw [ih b a i]
            by_cases hei : Even i
            · have hno1 : ¬ Even (i + 1) := fun h => hpar.1 h hei
              simp [hei, hno1]
            · have he1 : Even (i + 1) := hpar.2 hei
              simp [hei, he1]
      rw [hget B A (ω.drop n) j hj1, hget A B g j hj2, List.getElem_drop, List.getElem_take]
      have hhtj := hht j hjn
      have hget1 : ω.getD (j + n) 0 = ω[n + j]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        congr 1; omega
      have hget2 : ω.getD j 0 = ω[j]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hget1, hget2] at hhtj
      by_cases hej : Even j
      · simp only [hej, ite_true] at hhtj ⊢; exact hhtj
      · simp only [hej, ite_false] at hhtj ⊢; exact hhtj
  constructor
  · intro hc
    -- Step 1: Box propagation gives `rho 1 (subList ω m (m + n + 1)) = 0` for `0 ≤ m ≤ n - 1`
    have hbox := box_propagation_rho1 hs hlen hc
    -- Step 2: Adjacent-shift identity gives `ω[m + n] * ω[m + n + 1] = ω[m] * ω[m + 1]`
    have hpair : ∀ (m : ℕ) (_hm : m < n - 1),
        ω[m + n]'(by omega) * ω[m + n + 1]'(by omega) =
          ω[m]'(by omega) * ω[m + 1]'(by omega) := by
      intro m hm
      have hshift := rho_one_adj_shift (ω := ω) (m := m) (n := n) (by omega) (by omega)
      have hb1 := hbox m (by omega)
      have hb2 := hbox (m + 1) (by omega)
      rw [show m + 2 * s + 4 = m + n + 1 by omega] at hb1
      rw [show m + 1 + 2 * s + 4 = m + n + 2 by omega] at hb2
      rw [hb1, hb2, mul_zero, mul_zero, sub_self] at hshift
      have hprod_ne : (subList ω (m + 2) (m + n)).prod ≠ 0 := by
        apply List.prod_ne_zero
        intro hmem
        have hmem_w : (0 : R) ∈ ω :=
          List.mem_of_mem_drop (List.mem_of_mem_take hmem)
        exact hnz 0 hmem_w rfl
      exact sub_eq_zero.1 ((mul_eq_zero.1 hshift.symm).resolve_right hprod_ne)
    -- Step 3: Set `A := ω[n]`, `B := ω[0]` and prove twisted half-turn by induction on `j`
    let A : R := ω[n]'(by omega)
    let B : R := ω[0]'(by omega)
    have hA : A ≠ 0 := hnz _ (List.getElem_mem _)
    have hB : B ≠ 0 := hnz _ (List.getElem_mem _)
    have hht : ∀ j, j < n →
        if Even j then
          B * ω.getD (j + n) 0 = A * ω.getD j 0
        else
          A * ω.getD (j + n) 0 = B * ω.getD j 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [Even.zero, ite_true, zero_add]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact mul_comm B A
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hp := hpair j (by omega)
        have hget : ∀ i (hi : i < ω.length), ω.getD i 0 = ω[i]'hi := fun i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        rw [hget (j + 1 + n) (by omega), hget (j + 1) (by omega)]
        rw [hget (j + n) (by omega), hget j (by omega)] at hprev
        have hj_nz : ω[j]'(by omega) ≠ 0 := hnz _ (List.getElem_mem _)
        have hAB_nz : A * ω[j]'(by omega) ≠ 0 := mul_ne_zero hA hj_nz
        have hBA_nz : B * ω[j]'(by omega) ≠ 0 := mul_ne_zero hB hj_nz
        by_cases hej : Even j
        · have hno : ¬ Even (j + 1) := by rcases hej with ⟨m, rfl⟩; intro ⟨m', hm'⟩; omega
          simp only [hej, ite_true] at hprev
          simp only [hno, ite_false]
          have hmul : A * ω[j]'(by omega) * (A * ω[j + 1 + n]'(by omega)) =
              A * ω[j]'(by omega) * (B * ω[j + 1]'(by omega)) := by
            have hget_eq : ω[j + 1 + n]'(by omega) = ω[j + n + 1]'(by omega) := by congr 1; omega
            have h2 : B * ω[j + n]'(by omega) * ω[j + n + 1]'(by omega) =
                B * (ω[j]'(by omega) * ω[j + 1]'(by omega)) := by
              rw [mul_assoc, hp]
            rw [hprev] at h2
            rw [hget_eq]
            linear_combination A * h2
          exact mul_left_cancel₀ hAB_nz hmul
        · have he1 : Even (j + 1) := by
            rcases Nat.not_even_iff_odd.1 hej with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
          simp only [hej, ite_false] at hprev
          simp only [he1, ite_true]
          have hmul : B * ω[j]'(by omega) * (B * ω[j + 1 + n]'(by omega)) =
              B * ω[j]'(by omega) * (A * ω[j + 1]'(by omega)) := by
            have hget_eq : ω[j + 1 + n]'(by omega) = ω[j + n + 1]'(by omega) := by congr 1; omega
            have h2 : A * ω[j + n]'(by omega) * ω[j + n + 1]'(by omega) =
                A * (ω[j]'(by omega) * ω[j + 1]'(by omega)) := by
              rw [mul_assoc, hp]
            rw [hprev] at h2
            rw [hget_eq]
            linear_combination B * h2
          exact mul_left_cancel₀ hBA_nz hmul
    -- Step 4: Rescale `ω̃ = scaleAlt A B ω = g̃ ++ g̃` and deduce `tr M(g̃) = C g̃.prod`
    -- via `(M(g̃)^2) 1 0 = (M 0 0 + M 1 1) * M 1 0` and monicity of `M 1 0`!
    refine ⟨A, B, hA, hB, hht, ?_⟩
    rw [trace_scaleAlt_iff hg_len hA hB]
    have hc_scaled : ZeroEdgeCircuit (4 * s + 2) (scaleAlt A B ω) :=
      (zeroEdgeCircuit_scaleAlt_iff (by omega) hA hB (by omega) ⟨2 * s + 3, by omega⟩ hnz).2 hc
    rw [hscale_periodic A B hht] at hc_scaled
    set gS := scaleAlt A B g
    have hgS_len : gS.length = 2 * s + 3 := by simp [gS, scaleAlt_length, hg_len, hn_def]
    have hgS_ne : gS ≠ [] := by intro h; simp [h] at hgS_len
    have hggS_ne : gS ++ gS ≠ [] := by
      intro h; have := congrArg List.length h; simp [hgS_len] at this
    have hggS_len : (gS ++ gS).length = 2 * (2 * s + 3) := by simp [hgS_len]; omega
    have hggS_nz := hc_scaled.2.2.1
    rw [zeroEdgeCircuit_iff_rhoZ (by omega) (by omega) hggS_len hggS_nz] at hc_scaled
    rcases hc_scaled with ⟨_, hWt0, _, _, h2, _, _⟩
    set M := continuantMat gS
    have hM2_10 : (continuantMat (gS ++ gS)) 1 0 = (M 0 0 + M 1 1) * M 1 0 := by
      rw [continuantMat_append, mat2_mul_apply]; ring
    -- `M 1 0 = contPoly gS.tail` is monic of degree `s + 1`
    have hM10_lead : (M 1 0).coeff (s + 1) = 1 := by
      rw [show M 1 0 = continuantMat gS 1 0 from rfl, continuantMat_10 hgS_ne, contPoly_coeff]
      exact rho_half_even gS.tail (s + 1) (by simp [hgS_len]; omega)
    have hM10_deg_le : (M 1 0).natDegree ≤ s + 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro r hr
      rw [show M 1 0 = continuantMat gS 1 0 from rfl, continuantMat_10 hgS_ne, contPoly_coeff]
      exact rho_eq_zero_of_lt gS.tail r (by simp [hgS_len]; omega)
    have hM10_deg : (M 1 0).natDegree = s + 1 :=
      le_antisymm hM10_deg_le (le_natDegree_of_ne_zero (by rw [hM10_lead]; exact one_ne_zero))
    have hM10_monic : (M 1 0).Monic := by
      rw [Monic.def, leadingCoeff, hM10_deg, hM10_lead]
    -- `(continuantMat (gS ++ gS)) 1 0` has degree `≤ s + 1`
    have hM2_10_deg_le : ((continuantMat (gS ++ gS)) 1 0).natDegree ≤ s + 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro r hr
      rw [continuantMat_10 hggS_ne, contPoly_coeff]
      by_cases hhi : 2 * s + 2 < r
      · exact rho_eq_zero_of_lt (gS ++ gS).tail r (by simp [hggS_len]; omega)
      · by_cases htop : r = 2 * s + 2
        · subst htop
          rw [show ((2 * s + 3 : ℕ) : ℤ) - 1 = ↑(2 * s + 2) by omega, rhoZ_ofNat] at hWt0
          exact hWt0
        · have hz := h2 (2 * s + 1 - r) (by omega)
          rw [show ((2 * s + 3 : ℕ) : ℤ) - 2 - ↑(2 * s + 1 - r) = ↑r by omega, rhoZ_ofNat] at hz
          exact hz
    -- Hence `M 0 0 + M 1 1` has `natDegree = 0`!
    have htr_deg : (M 0 0 + M 1 1).natDegree = 0 := by
      by_cases htr0 : M 0 0 + M 1 1 = 0
      · simp [htr0]
      · have hmul_deg := hM10_monic.natDegree_mul' htr0
        rw [mul_comm, ← hM2_10, hM10_deg] at hmul_deg
        omega
    rw [eq_C_of_natDegree_eq_zero htr_deg]
    congr 1
    simp [M, continuantMat_00, continuantMat_11 (show 2 ≤ gS.length by omega),
      contPoly_coeff, rho_zero]
  · rintro ⟨A, B, hA, hB, hht, htr⟩
    have htrS : continuantMat (scaleAlt A B g) 0 0 + continuantMat (scaleAlt A B g) 1 1 =
        C (scaleAlt A B g).prod := (trace_scaleAlt_iff hg_len hA hB).1 htr
    have hgS_nz : ∀ x ∈ scaleAlt A B g, x ≠ 0 := by
      have hgen : ∀ (a b : R) (w : List R), a ≠ 0 → b ≠ 0 → (∀ x ∈ w, x ≠ 0) →
          ∀ x ∈ scaleAlt a b w, x ≠ 0 := by
        intro a b w ha hb hw
        induction w generalizing a b with
        | nil => intro x hx; simp [scaleAlt] at hx
        | cons y rest ih =>
          rw [scaleAlt_cons]
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hmem
          · exact mul_ne_zero ha (hw y (List.mem_cons_self ..))
          · exact ih b a hb ha (fun z hz => hw z (List.mem_cons_of_mem _ hz)) x hmem
      exact hgen A B g hA hB hg_nz
    have hcS : ZeroEdgeCircuit (4 * s + 2) (scaleAlt A B g ++ scaleAlt A B g) :=
      zeroEdgeCircuit_periodic_of_trace (by rw [scaleAlt_length, hg_len]) hgS_nz htrS
    rw [← hscale_periodic A B hht] at hcS
    exact (zeroEdgeCircuit_scaleAlt_iff (by omega) hA hB (by omega) ⟨2 * s + 3, by omega⟩ hnz).1 hcS

/-- Combined statement of **Theorem 7(a)**: `D(4 * s + 1, R)` and `D(4 * s + 2, R)` share the
exact same twisted half-turn + continuant matrix characterization, and rescaling `g` by `(A, B)`
produces a strictly periodic circuit `(g̃, g̃)` of `D(4 * s + 2, R)`. -/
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
        C A * continuantMat (ω.take (2 * s + 3)) 0 0 +
          C B * continuantMat (ω.take (2 * s + 3)) 1 1 =
          C (A * (ω.take (2 * s + 3)).prod)) ∧
    (∀ A B : R, A ≠ 0 → B ≠ 0 →
      C A * continuantMat (ω.take (2 * s + 3)) 0 0 +
        C B * continuantMat (ω.take (2 * s + 3)) 1 1 =
        C (A * (ω.take (2 * s + 3)).prod) →
      ZeroEdgeCircuit (4 * s + 2)
        (scaleAlt A B (ω.take (2 * s + 3)) ++ scaleAlt A B (ω.take (2 * s + 3)))) := by
  refine ⟨zeroEdgeCircuit_4s_plus_1_iff_4s_plus_2 hs, half_turn_criterion hs hlen hnz, ?_⟩
  intro A B hA hB htr
  set g := ω.take (2 * s + 3)
  have hg_len : g.length = 2 * s + 3 := by simp [g, hlen]; omega
  have hg_nz : ∀ x ∈ g, x ≠ 0 := fun x hx => hnz x (List.mem_of_mem_take hx)
  have htrS := (trace_scaleAlt_iff hg_len hA hB).1 htr
  have hgS_nz : ∀ x ∈ scaleAlt A B g, x ≠ 0 := by
    have hgen : ∀ (a b : R) (w : List R), a ≠ 0 → b ≠ 0 → (∀ x ∈ w, x ≠ 0) →
        ∀ x ∈ scaleAlt a b w, x ≠ 0 := by
      intro a b w ha hb hw
      induction w generalizing a b with
      | nil => intro x hx; simp [scaleAlt] at hx
      | cons y rest ih =>
        rw [scaleAlt_cons]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hmem
        · exact mul_ne_zero ha (hw y (List.mem_cons_self ..))
        · exact ih b a hb ha (fun z hz => hw z (List.mem_cons_of_mem _ hz)) x hmem
    exact hgen A B g hA hB hg_nz
  exact zeroEdgeCircuit_periodic_of_trace (by rw [scaleAlt_length, hg_len]) hgS_nz htrS

/-- Exact girth corollary from a periodic continuant witness (`g.length = 2 * s + 3`, `s ≥ 1`). -/
theorem exact_girth_of_periodic_continuant {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}
    (hs : 1 ≤ s) {g : List R} (hlen : g.length = 2 * s + 3) (hnz : ∀ x ∈ g, x ≠ 0)
    (htr : continuantMat g 0 0 + continuantMat g 1 1 = C g.prod) :
    HasExactGirth (DGraph (4 * s + 1) R) (4 * s + 6) ∧
    HasExactGirth (DGraph (4 * s + 2) R) (4 * s + 6) := by
  have hc2 := zeroEdgeCircuit_periodic_of_trace hlen hnz htr
  have hc1 := (zeroEdgeCircuit_4s_plus_1_iff_4s_plus_2 hs).2 hc2
  have hlen2 : (g ++ g).length = 4 * s + 6 := by simp [hlen]; omega
  have hw1 : ClosedNBWalk (DGraph (4 * s + 1) R) (4 * s + 6) := by
    rw [← hlen2]; exact closedNBWalk_of_zeroEdgeCircuit (by omega) hc1
  have hw2 : ClosedNBWalk (DGraph (4 * s + 2) R) (4 * s + 6) := by
    rw [← hlen2]; exact closedNBWalk_of_zeroEdgeCircuit (by omega) hc2
  have hge1 : GirthAtLeast (DGraph (4 * s + 1) R) (4 * s + 6) := by
    have h := D_odd_girthAtLeast (k := 2 * s) (by omega) R
    rw [show 2 * (2 * s) + 1 = 4 * s + 1 by omega, show 2 * (2 * s) + 6 = 4 * s + 6 by omega] at h
    exact h
  have hge2 : GirthAtLeast (DGraph (4 * s + 2) R) (4 * s + 6) := by
    have h := D_even_girthAtLeast (k := 2 * s + 1) (by omega) R
    rw [show 2 * (2 * s + 1) + 4 = 4 * s + 6 by omega, show 2 * (2 * s + 1) = 4 * s + 2 by omega] at h
    exact h
  exact ⟨hasExactGirth_of_closed_nb_walk_of_girthAtLeast hge1 hw1,
    hasExactGirth_of_closed_nb_walk_of_girthAtLeast hge2 hw2⟩

/-! ### Part 4: Antiperiodic Continuant Criterion (`D(4s - 1, R)` and `D(4s, R)`) -/

/-- Exact matrix formula for `continuantMat (b ++ b.map (-·))` when `b` has even length `2 * m`:
`M(b ++ (-b)) = (M 0 0 - M 1 1) • !![M 0 0, -M 0 1; M 1 0, -M 1 1] + X^(2 * m) • 1`. -/
lemma continuantMat_antiperiodic {R : Type*} [CommRing R] {m : ℕ} {b : List R}
    (hlen : b.length = 2 * m) :
    let M := continuantMat b
    continuantMat (b ++ b.map (-·)) =
      (M 0 0 - M 1 1) •
        Matrix.of (fun (i j : Fin 2) =>
          match i.val, j.val with
          | 0, 0 => M 0 0
          | 0, 1 => -M 0 1
          | 1, 0 => M 1 0
          | _, _ => -M 1 1) +
      (X : Polynomial R) ^ (2 * m) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial R)) := by
  let D : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
    Matrix.of fun i j => match i.val, j.val with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0
  have hD_sq : D * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, mat2_mul_apply]
  have hU_neg : ∀ x : R, Umat (-x) = -(D * Umat x * D) := by
    intro x
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Umat_00, Umat_01, Umat_10, Umat_11, mat2_mul_apply]
  have hM_neg : ∀ w : List R,
      continuantMat (w.map (-·)) = (-1 : Polynomial R) ^ w.length • (D * continuantMat w * D) := by
    intro w
    induction w with
    | nil =>
      simp only [List.map_nil, List.length_nil, pow_zero, one_smul, continuantMat, Matrix.mul_one]
      exact hD_sq.symm
    | cons x ws ih =>
      simp only [List.map_cons, continuantMat, List.length_cons, pow_succ']
      rw [hU_neg x, ih]
      have hmul : -(D * Umat x * D) * ((-1 : Polynomial R) ^ ws.length • (D * continuantMat ws * D)) =
          ((-1 : Polynomial R) * (-1) ^ ws.length) • (D * Umat x * (D * D) * continuantMat ws * D) := by
        rw [Matrix.neg_mul, Matrix.mul_smul, ← neg_smul, neg_eq_neg_one_mul]
        simp only [Matrix.mul_assoc]
      rw [hmul, hD_sq, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
  dsimp only
  rw [continuantMat_append, hM_neg b, hlen]
  have hp1 : (-1 : Polynomial R) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  rw [hp1, one_smul]
  have hdet : (continuantMat b).det = X ^ (2 * m) := by
    rw [continuantMat_det, hlen, pow_mul, neg_sq, ← pow_mul]
  rw [Matrix.det_fin_two] at hdet
  apply Matrix.ext
  intro i j
  match i, j with
  | 0, 0 =>
    simp only [D, mat2_mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte]
    linear_combination hdet
  | 0, 1 =>
    simp only [D, mat2_mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte,
      zero_ne_one]
    ring
  | 1, 0 =>
    simp only [D, mat2_mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte,
      one_ne_zero]
    ring
  | 1, 1 =>
    simp only [D, mat2_mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte]
    linear_combination hdet

/-- **Sufficiency of the antiperiodic continuant criterion (`D(4s - 1, R)` and `D(4s, R)`):**
for `s ≥ 1` and a nonzero half-type `b` of length `2 * s + 2` over any commutative ring `R`,
if `continuantMat b 0 0 - continuantMat b 1 1 = C b.prod`, then `b ++ b.map (-·)` is a zero-edge
circuit of `D(4 * s, R)` (and hence yields exact girth `4 * s + 4` in `D(4 * s - 1, R)` and
`D(4 * s, R)` over any integral domain `R`). -/
theorem zeroEdgeCircuit_antiperiodic {R : Type*} [CommRing R] {s : ℕ} (hs : 1 ≤ s)
    {b : List R} (hlen : b.length = 2 * s + 2) (hnz : ∀ x ∈ b, x ≠ 0)
    (hdiff : continuantMat b 0 0 - continuantMat b 1 1 = C b.prod) :
    ZeroEdgeCircuit (4 * s) (b ++ b.map (-·)) := by
  set ω := b ++ b.map (-·)
  have hlen2 : ω.length = 2 * (2 * s + 2) := by simp [ω, hlen]; omega
  have hnz2 : ∀ x ∈ ω, x ≠ 0 := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hnz x h
    · rcases List.mem_map.1 h with ⟨y, hy, rfl⟩
      exact neg_ne_zero.2 (hnz y hy)
  rw [zeroEdgeCircuit_iff_rhoZ (by omega) (by omega) hlen2 hnz2]
  have hM2 := continuantMat_antiperiodic (m := s + 1) (by omega : b.length = 2 * (s + 1))
  dsimp only at hM2
  rw [hdiff] at hM2
  have hne_b : b ≠ [] := by intro h; simp [h] at hlen
  have hne_ω : ω ≠ [] := by intro h; simp [h] at hlen2
  have hb2 : 2 ≤ b.length := by omega
  have hω2 : 2 ≤ ω.length := by omega
  have h2m : 2 * (s + 1) = 2 * s + 2 := by omega
  rw [h2m] at hM2
  have h00 : ∀ r, s + 2 ≤ r → r ≤ 2 * s + 1 → rho r ω = 0 := by
    intro r hr1 hr2
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial R) => (A 0 0).coeff r) hM2
    change (continuantMat ω 0 0).coeff r = _ at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Fin.val_zero,
      Matrix.one_apply_eq, smul_eq_mul, coeff_add, coeff_C_mul, mul_one, coeff_X_pow,
      show r ≠ 2 * s + 2 by omega, ↓reduceIte, add_zero, continuantMat_00, contPoly_coeff] at h
    rw [rho_eq_zero_of_lt b r (by omega), mul_zero] at h
    exact h
  have h01 : ∀ r, s + 1 ≤ r → r ≤ 2 * s + 1 → rho r ω.dropLast = 0 := by
    intro r hr1 hr2
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial R) => (A 0 1).coeff (r + 1)) hM2
    change (continuantMat ω 0 1).coeff (r + 1) = _ at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_zero, add_zero,
      mul_neg, coeff_neg, coeff_C_mul, continuantMat_01 hne_ω, continuantMat_01 hne_b,
      coeff_X_mul, contPoly_coeff] at h
    rw [rho_eq_zero_of_lt b.dropLast r (by simp [hlen]; omega), mul_zero, neg_zero] at h
    exact h
  have h10 : ∀ r, s + 1 ≤ r → r ≤ 2 * s + 1 → rho r ω.tail = 0 := by
    intro r hr1 hr2
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial R) => (A 1 0).coeff r) hM2
    change (continuantMat ω 1 0).coeff r = _ at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero, add_zero,
      coeff_C_mul, continuantMat_10 hne_ω, continuantMat_10 hne_b, contPoly_coeff] at h
    rw [rho_eq_zero_of_lt b.tail r (by simp [hlen]; omega), mul_zero] at h
    exact h
  have h11 : ∀ r, s + 1 ≤ r → r ≤ 2 * s → rho r ω.tail.dropLast = 0 := by
    intro r hr1 hr2
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial R) => (A 1 1).coeff (r + 1)) hM2
    change (continuantMat ω 1 1).coeff (r + 1) = _ at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Fin.val_one,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_neg, coeff_add, coeff_neg, coeff_C_mul,
      coeff_X_pow, show r + 1 ≠ 2 * s + 2 by omega, ↓reduceIte, add_zero,
      continuantMat_11 hω2, continuantMat_11 hb2, coeff_X_mul, contPoly_coeff] at h
    rw [rho_eq_zero_of_lt b.tail.dropLast r (by simp [hlen]; omega), mul_zero, neg_zero] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ((2 * s + 2 : ℕ) : ℤ) - 1 = ↑(2 * s + 1) by omega, rhoZ_ofNat]
    exact h01 (2 * s + 1) (by omega) le_rfl
  · rw [show ((2 * s + 2 : ℕ) : ℤ) - 1 = ↑(2 * s + 1) by omega, rhoZ_ofNat]
    exact h10 (2 * s + 1) (by omega) le_rfl
  · rw [show ((2 * s + 2 : ℕ) : ℤ) - 2 = ↑(2 * s) by omega, rhoZ_ofNat]
    exact h11 (2 * s) (by omega) le_rfl
  · intro j hj
    rw [show ((2 * s + 2 : ℕ) : ℤ) - 1 - j = ↑(2 * s + 1 - j) by omega, rhoZ_ofNat]
    exact h00 (2 * s + 1 - j) (by omega) (by omega)
  · intro j hj
    rw [show ((2 * s + 2 : ℕ) : ℤ) - 2 - j = ↑(2 * s - j) by omega, rhoZ_ofNat]
    exact h10 (2 * s - j) (by omega) (by omega)
  · intro j hj
    rw [show ((2 * s + 2 : ℕ) : ℤ) - 2 - j = ↑(2 * s - j) by omega, rhoZ_ofNat]
    exact h01 (2 * s - j) (by omega) (by omega)
  · intro j hj
    rw [show ((2 * s + 2 : ℕ) : ℤ) - 3 - j = ↑(2 * s - 1 - j) by omega, rhoZ_ofNat]
    exact h11 (2 * s - 1 - j) (by omega) (by omega)

/-- Exact girth corollary from an antiperiodic continuant witness (`b.length = 2 * s + 2`, `s ≥ 1`). -/
theorem exact_girth_of_antiperiodic_continuant {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}
    (hs : 1 ≤ s) {b : List R} (hlen : b.length = 2 * s + 2) (hnz : ∀ x ∈ b, x ≠ 0)
    (hdiff : continuantMat b 0 0 - continuantMat b 1 1 = C b.prod) :
    HasExactGirth (DGraph (4 * s - 1) R) (4 * s + 4) ∧
    HasExactGirth (DGraph (4 * s) R) (4 * s + 4) := by
  have hc := zeroEdgeCircuit_antiperiodic hs hlen hnz hdiff
  have hlen2 : (b ++ b.map (-·)).length = 4 * s + 4 := by simp [hlen]; omega
  have hw4s : ClosedNBWalk (DGraph (4 * s) R) (4 * s + 4) := by
    rw [← hlen2]; exact closedNBWalk_of_zeroEdgeCircuit (by omega) hc
  have hge4s : GirthAtLeast (DGraph (4 * s) R) (4 * s + 4) := by
    have h := D_even_girthAtLeast (k := 2 * s) (by omega) R
    rw [show 2 * (2 * s) = 4 * s by omega] at h
    exact h
  have hex4s := hasExactGirth_of_closed_nb_walk_of_girthAtLeast hge4s hw4s
  have hge4sm1 : GirthAtLeast (DGraph (4 * s - 1) R) (4 * s + 4) := by
    have h := D_odd_girthAtLeast (k := 2 * s - 1) (by omega) R
    rw [show 2 * (2 * s - 1) + 1 = 4 * s - 1 by omega, show 2 * (2 * s - 1) + 6 = 4 * s + 4 by omega] at h
    exact h
  have hle4sm1 : GirthAtMost (DGraph (4 * s - 1) R) (4 * s + 4) :=
    girthAtMost_of_le (by omega) (by omega) hex4s.girthAtMost
  exact ⟨hasExactGirth_of_le_ge hge4sm1 hle4sm1, hex4s⟩

/-! ### Part 5: Interleaving Lift Matrix Identity & Proposition 10 (`prop:8w-lift`) -/

/-- Interleave `1` and `-1` after consecutive pairs:
`[a, b, ...] ↦ [a, 1, b, -1, ...]`. -/
def interleavePos {R : Type*} [CommRing R] : List R → List R
  | [] => []
  | [a] => [a, 1]
  | a :: b :: rest => a :: 1 :: b :: (-1) :: interleavePos rest

/-- Proposition 10 signed interleaving lift (`α = -1` normalization):
replaces odd 1-based `ω_m` by `(-ω_m, +1)` and even 1-based `ω_m` by `(+ω_m, -1)`. -/
def interleaveLift {R : Type*} [CommRing R] : List R → List R
  | [] => []
  | [a] => [-a, 1]
  | a :: b :: rest => (-a) :: 1 :: b :: (-1) :: interleaveLift rest

lemma interleaveLift_eq_interleavePos_scaleAlt {R : Type*} [CommRing R] :
    ∀ w : List R, interleaveLift w = interleavePos (scaleAlt (-1) 1 w)
  | [] => rfl
  | [a] => by simp [interleaveLift, interleavePos, scaleAlt]
  | a :: b :: rest => by
    simp [interleaveLift, interleavePos, scaleAlt,
      interleaveLift_eq_interleavePos_scaleAlt rest]

lemma interleavePos_length {R : Type*} [CommRing R] :
    ∀ w : List R, (interleavePos w).length = 2 * w.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by simp [interleavePos, interleavePos_length rest]; omega

lemma interleaveLift_length {R : Type*} [CommRing R] (w : List R) :
    (interleaveLift w).length = 2 * w.length := by
  rw [interleaveLift_eq_interleavePos_scaleAlt, interleavePos_length, scaleAlt_length]

lemma mem_interleavePos {R : Type*} [CommRing R] :
    ∀ (w : List R) (x : R), x ∈ interleavePos w → x = 1 ∨ x = -1 ∨ x ∈ w
  | [], _, hx => by simp [interleavePos] at hx
  | [a], x, hx => by
    simp [interleavePos] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inr (List.mem_singleton_self _))
    · exact Or.inl rfl
  | a :: b :: rest, x, hx => by
    simp only [interleavePos, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hrest
    · exact Or.inr (Or.inr (List.mem_cons_self ..))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · exact Or.inr (Or.inl rfl)
    · rcases mem_interleavePos rest x hrest with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))

lemma mem_interleaveLift {R : Type*} [CommRing R] :
    ∀ (w : List R) (x : R), x ∈ interleaveLift w →
      x = 1 ∨ x = -1 ∨ (∃ y ∈ w, x = y ∨ x = -y)
  | [], _, hx => by simp [interleaveLift] at hx
  | [a], x, hx => by
    simp [interleaveLift] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inr ⟨a, List.mem_singleton_self _, Or.inr rfl⟩)
    · exact Or.inl rfl
  | a :: b :: rest, x, hx => by
    simp only [interleaveLift, List.mem_cons] at hx
    rcases hx with rfl | rfl | h | rfl | hrest
    · exact Or.inr (Or.inr ⟨a, List.mem_cons_self .., Or.inr rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..), Or.inl h⟩)
    · exact Or.inr (Or.inl rfl)
    · rcases mem_interleaveLift rest x hrest with h | h | ⟨y, hy, hxy⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), hxy⟩)

/-- Polynomial substitution `p(X) ↦ p(-X^2)`. -/
noncomputable def substNegSq {R : Type*} [CommRing R] (p : Polynomial R) : Polynomial R :=
  p.comp (-(X ^ 2))

lemma substNegSq_add {R : Type*} [CommRing R] (p q : Polynomial R) :
    substNegSq (p + q) = substNegSq p + substNegSq q := Polynomial.add_comp

lemma substNegSq_mul {R : Type*} [CommRing R] (p q : Polynomial R) :
    substNegSq (p * q) = substNegSq p * substNegSq q := Polynomial.mul_comp p q _

lemma substNegSq_C {R : Type*} [CommRing R] (a : R) :
    substNegSq (C a) = C a := Polynomial.C_comp

lemma substNegSq_X {R : Type*} [CommRing R] :
    substNegSq (X : Polynomial R) = -(X ^ 2) := Polynomial.X_comp

lemma substNegSq_one {R : Type*} [CommRing R] :
    substNegSq (1 : Polynomial R) = 1 := Polynomial.one_comp

lemma substNegSq_zero {R : Type*} [CommRing R] :
    substNegSq (0 : Polynomial R) = 0 := Polynomial.zero_comp

lemma substNegSq_coeff_even {R : Type*} [CommRing R] (p : Polynomial R) (r : ℕ) :
    (substNegSq p).coeff (2 * r) = (-1 : R) ^ r * p.coeff r := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [substNegSq_add, coeff_add, ihp, ihq, coeff_add, mul_add]
  | monomial n a =>
    rw [substNegSq, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    rw [show (-(X ^ 2) : Polynomial R) ^ n = C ((-1 : R) ^ n) * X ^ (2 * n) by
      rw [neg_pow, ← pow_mul, map_pow, map_neg, map_one, mul_comm]]
    rw [← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases h : r = n
    · subst h; simp [mul_comm]
    · have h2 : 2 * r ≠ 2 * n := by omega
      simp [h, h2]

lemma substNegSq_coeff_odd {R : Type*} [CommRing R] (p : Polynomial R) (r : ℕ) :
    (substNegSq p).coeff (2 * r + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [substNegSq_add, coeff_add, ihp, ihq, add_zero]
  | monomial n a =>
    rw [substNegSq, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    rw [show (-(X ^ 2) : Polynomial R) ^ n = C ((-1 : R) ^ n) * X ^ (2 * n) by
      rw [neg_pow, ← pow_mul, map_pow, map_neg, map_one, mul_comm]]
    rw [← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    simp [show 2 * r + 1 ≠ 2 * n by omega]

/-- **Master `2 × 2` interleaving matrix conjugation identity (proves all 8 equations of XCT
Lemma 3 at once!):** for any `w` of even length `2 * L`,
`continuantMat (interleavePos w) = (-1)^L • (Q⁻¹ * (continuantMat w).map substNegSq * Q)`
where `Q = !![1, -X; 0, 1]` and `Q⁻¹ = !![1, X; 0, 1]`. -/
theorem continuantMat_interleavePos {R : Type*} [CommRing R] :
    ∀ (L : ℕ) (w : List R), w.length = 2 * L →
      let Q : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
        Matrix.of fun i j => match i.val, j.val with | 0, 0 => 1 | 0, 1 => -X | 1, 1 => 1 | _, _ => 0
      let Qinv : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
        Matrix.of fun i j => match i.val, j.val with | 0, 0 => 1 | 0, 1 => X | 1, 1 => 1 | _, _ => 0
      continuantMat (interleavePos w) =
        (-1 : Polynomial R) ^ L • (Qinv * (continuantMat w).map substNegSq * Q) := by
  intro L
  induction L with
  | zero =>
    intro w hlen
    cases w with
    | nil =>
      dsimp only
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [interleavePos, continuantMat, mat2_mul_apply, substNegSq_one, substNegSq_zero]
    | cons _ _ => simp at hlen
  | succ L ih =>
    intro w hlen
    match w with
    | [] => simp at hlen
    | [_] => simp at hlen; omega
    | a :: b :: rest =>
      have hrest : rest.length = 2 * L := by simp at hlen; omega
      have hih := ih rest hrest
      dsimp only at hih ⊢
      let Q : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
        Matrix.of fun i j => match i.val, j.val with | 0, 0 => 1 | 0, 1 => -X | 1, 1 => 1 | _, _ => 0
      let Qinv : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
        Matrix.of fun i j => match i.val, j.val with | 0, 0 => 1 | 0, 1 => X | 1, 1 => 1 | _, _ => 0
      have hQQ : Q * Qinv = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Qinv, mat2_mul_apply]
      have hblock : Umat a * Umat (1 : R) * Umat b * Umat (-1 : R) =
          (-1 : Polynomial R) • (Qinv * ((Umat a * Umat b).map substNegSq) * Q) := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          simp [Q, Qinv, mat2_mul_apply, Umat_00, Umat_01, Umat_10, Umat_11,
            substNegSq_add, substNegSq_mul, substNegSq_C, substNegSq_X,
            map_neg, map_one] <;> ring
      have hmap_mul : ∀ A B : Matrix (Fin 2) (Fin 2) (Polynomial R),
          (A * B).map substNegSq = A.map substNegSq * B.map substNegSq := by
        intro A B
        apply Matrix.ext; intro i j
        simp [mat2_mul_apply, substNegSq_add, substNegSq_mul]
      change Umat a * (Umat (1 : R) * (Umat b * (Umat (-1 : R) * continuantMat (interleavePos rest)))) = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hblock, hih]
      have hstep : (-1 : Polynomial R) • (Qinv * (Umat a * Umat b).map substNegSq * Q) *
          ((-1 : Polynomial R) ^ L • (Qinv * (continuantMat rest).map substNegSq * Q)) =
          ((-1 : Polynomial R) * (-1) ^ L) •
            (Qinv * (Umat a * Umat b).map substNegSq * (Q * Qinv) * (continuantMat rest).map substNegSq * Q) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp only [Matrix.mul_assoc]
      rw [hstep, hQQ, Matrix.mul_one, ← pow_succ']
      congr 1
      change Qinv * (Umat a * Umat b).map substNegSq * (continuantMat rest).map substNegSq * Q =
        Qinv * (Umat a * (Umat b * continuantMat rest)).map substNegSq * Q
      rw [← Matrix.mul_assoc (Umat a), hmap_mul (Umat a * Umat b) (continuantMat rest),
        Matrix.mul_assoc Qinv]

/-- Explicit coefficient extraction from `continuantMat_interleavePos` (all 8 XCT Lemma 3 equations
in unified `rho` form, for any `w` of even length `2 * L`, `L ≥ 1`). -/
lemma rho_interleavePos_all {R : Type*} [CommRing R] {L : ℕ} (hL : 1 ≤ L)
    {w : List R} (hlen : w.length = 2 * L) :
    let u := interleavePos w
    (∀ r : ℕ, rho (2 * r) u = (-1 : R) ^ (L + r) * rho r w) ∧
    (∀ r : ℕ, rho (2 * r + 1) u = (-1 : R) ^ (L + r) * rho r w.tail) ∧
    (∀ r : ℕ, rho (2 * r) u.tail = (-1 : R) ^ (L + r) * rho r w.tail) ∧
    (∀ r : ℕ, rho (2 * r + 1) u.tail = 0) ∧
    (∀ r : ℕ, rho (2 * r) u.tail.dropLast = (-1 : R) ^ (L + r + 1) * rho r w.tail) ∧
    (∀ r : ℕ, rho (2 * r + 1) u.tail.dropLast = (-1 : R) ^ (L + r + 1) * rho r w.tail.dropLast) ∧
    (∀ r : ℕ, rho (2 * r) u.dropLast =
      (-1 : R) ^ (L + r) * ((if r = 0 then 0 else rho (r - 1) w.tail.dropLast) - rho r w)) ∧
    (∀ r : ℕ, rho (2 * r + 1) u.dropLast =
      (-1 : R) ^ (L + r + 1) * (rho r w.dropLast + rho r w.tail)) := by
  have hM := continuantMat_interleavePos L w hlen
  dsimp only at hM ⊢
  set u := interleavePos w
  have hne_w : w ≠ [] := by intro h; simp [h] at hlen; omega
  have hne_u : u ≠ [] := by
    intro h; have := congrArg List.length h; rw [interleavePos_length, hlen] at this; simp at this; omega
  have hw2 : 2 ≤ w.length := by omega
  have hu2 : 2 ≤ u.length := by rw [interleavePos_length, hlen]; omega
  set A := (continuantMat w) 0 0
  set B := (continuantMat w) 0 1
  set C0 := (continuantMat w) 1 0
  set D0 := (continuantMat w) 1 1
  have h00 : continuantMat u 0 0 = (-1 : Polynomial R) ^ L * (substNegSq A + X * substNegSq C0) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial R) => M 0 0) hM
    simp only [mat2_mul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      Fin.val_zero, Fin.val_one, one_mul] at h
    rw [h]; ring
  have h10 : continuantMat u 1 0 = (-1 : Polynomial R) ^ L * substNegSq C0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial R) => M 1 0) hM
    simp only [mat2_mul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      Fin.val_zero, Fin.val_one, one_mul, zero_mul, zero_add] at h
    rw [h]; ring
  have h11 : continuantMat u 1 1 = (-1 : Polynomial R) ^ L * (substNegSq D0 - X * substNegSq C0) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial R) => M 1 1) hM
    simp only [mat2_mul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      Fin.val_zero, Fin.val_one, one_mul, zero_mul, zero_add] at h
    rw [h]; ring
  have h01 : continuantMat u 0 1 =
      (-1 : Polynomial R) ^ L * (substNegSq B + X * substNegSq D0 - X * substNegSq A - X ^ 2 * substNegSq C0) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial R) => M 0 1) hM
    simp only [mat2_mul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      Fin.val_zero, Fin.val_one, one_mul] at h
    rw [h]; ring
  have hneg_pow : (-1 : Polynomial R) ^ L = C ((-1 : R) ^ L) := by rw [map_pow, map_neg, map_one]
  have hA_c : ∀ r, A.coeff r = rho r w := fun r => by simp [A, continuantMat_00, contPoly_coeff]
  have hC_c : ∀ r, C0.coeff r = rho r w.tail := fun r => by simp [C0, continuantMat_10 hne_w, contPoly_coeff]
  have hB_c : ∀ r, B.coeff (r + 1) = rho r w.dropLast := fun r => by
    simp [B, continuantMat_01 hne_w, contPoly_coeff]
  have hD_c : ∀ r, D0.coeff r = if r = 0 then 0 else rho (r - 1) w.tail.dropLast := by
    intro r
    simp only [D0, continuantMat_11 hw2]
    cases r with
    | zero => simp
    | succ r => simp [contPoly_coeff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have h := congrArg (fun p : Polynomial R => p.coeff (2 * r)) h00
    rw [continuantMat_00, contPoly_coeff, hneg_pow, coeff_C_mul, coeff_add, substNegSq_coeff_even,
      hA_c] at h
    have hodd : (X * substNegSq C0).coeff (2 * r) = 0 := by
      cases r with
      | zero => simp
      | succ r => rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, coeff_X_mul, substNegSq_coeff_odd]
    rw [hodd, add_zero, ← mul_assoc, ← pow_add] at h; exact h
  · intro r
    have h := congrArg (fun p : Polynomial R => p.coeff (2 * r + 1)) h00
    rw [continuantMat_00, contPoly_coeff, hneg_pow, coeff_C_mul, coeff_add, substNegSq_coeff_odd,
      zero_add, coeff_X_mul, substNegSq_coeff_even, hC_c, ← mul_assoc, ← pow_add] at h
    exact h
  · intro r
    have h := congrArg (fun p : Polynomial R => p.coeff (2 * r)) h10
    rw [continuantMat_10 hne_u, contPoly_coeff, hneg_pow, coeff_C_mul, substNegSq_coeff_even,
      hC_c, ← mul_assoc, ← pow_add] at h
    exact h
  · intro r
    have h := congrArg (fun p : Polynomial R => p.coeff (2 * r + 1)) h10
    rw [continuantMat_10 hne_u, contPoly_coeff, hneg_pow, coeff_C_mul, substNegSq_coeff_odd,
      mul_zero] at h
    exact h
  · intro r
    have h := congrArg (fun p : Polynomial R => p.coeff (2 * r + 1)) h11
    rw [continuantMat_11 hu2, coeff_X_mul, contPoly_coeff, hneg_pow, coeff_C_mul, coeff_sub,
      substNegSq_coeff_odd, zero_sub, coeff_X_mul, substNegSq_coeff_even, hC_c] at h
    rw [h, pow_succ, pow_add]; ring
  · intro r
    have h := congrArg (fun p : Polynomial R => p.coeff (2 * r + 2)) h11
    rw [continuantMat_11 hu2, show 2 * r + 2 = (2 * r + 1) + 1 by omega, coeff_X_mul,
      contPoly_coeff, hneg_pow, coeff_C_mul, coeff_sub,
      show 2 * r + 1 + 1 = 2 * (r + 1) by omega, substNegSq_coeff_even, hD_c,
      if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel] at h
    have hx : (X * substNegSq C0).coeff (2 * (r + 1)) = 0 := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, coeff_X_mul, substNegSq_coeff_odd]
    rw [hx, sub_zero, ← mul_assoc, ← pow_add] at h
    simpa [Nat.add_assoc] using h
  · intro r
    have h := congrArg (fun p : Polynomial R => p.coeff (2 * r + 1)) h01
    rw [continuantMat_01 hne_u, coeff_X_mul, contPoly_coeff, hneg_pow, coeff_C_mul,
      coeff_sub, coeff_sub, coeff_add, substNegSq_coeff_odd, zero_add,
      coeff_X_mul, coeff_X_mul, substNegSq_coeff_even, substNegSq_coeff_even, hD_c, hA_c] at h
    have hx2 : (X ^ 2 * substNegSq C0).coeff (2 * r + 1) = 0 := by
      rw [show X ^ 2 * substNegSq C0 = X * (X * substNegSq C0) by ring, coeff_X_mul]
      cases r with
      | zero => simp
      | succ r => rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, coeff_X_mul, substNegSq_coeff_odd]
    rw [hx2, sub_zero] at h
    rw [h, pow_add]; ring
  · intro r
    have h := congrArg (fun p : Polynomial R => p.coeff (2 * r + 2)) h01
    rw [continuantMat_01 hne_u, show 2 * r + 2 = (2 * r + 1) + 1 by omega, coeff_X_mul,
      contPoly_coeff, hneg_pow, coeff_C_mul, coeff_sub, coeff_sub, coeff_add,
      show 2 * r + 1 + 1 = 2 * (r + 1) by omega, substNegSq_coeff_even, hB_c] at h
    have hxd : (X * substNegSq D0).coeff (2 * (r + 1)) = 0 := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, coeff_X_mul, substNegSq_coeff_odd]
    have hxa : (X * substNegSq A).coeff (2 * (r + 1)) = 0 := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, coeff_X_mul, substNegSq_coeff_odd]
    have hxc : (X ^ 2 * substNegSq C0).coeff (2 * (r + 1)) = (-1 : R) ^ r * rho r w.tail := by
      rw [show X ^ 2 * substNegSq C0 = X * (X * substNegSq C0) by ring,
        show 2 * (r + 1) = (2 * r + 1) + 1 by omega, coeff_X_mul, coeff_X_mul,
        substNegSq_coeff_even, hC_c]
    rw [hxd, hxa, hxc, add_zero, sub_zero] at h
    rw [h, pow_succ, pow_add, pow_succ]; ring

/-- **XCT Lemma 4 (circuit-type interleaving lift `D(2s, R) → D(4s + 3, R)`):**
over any nontrivial commutative ring `R` (`(1 : R) ≠ 0`), for `s ≥ 1`, any zero-edge circuit `ω`
of `D(2 * s, R)` lifts via `interleavePos ω` to a zero-edge circuit of `D(4 * s + 3, R)` of double
the length. -/
theorem zeroEdgeCircuit_interleavePos_4s_plus_3 {R : Type*} [CommRing R] [Nontrivial R]
    {s : ℕ} (hs : 1 ≤ s) {ω : List R} (hc : ZeroEdgeCircuit (2 * s) ω) :
    ZeroEdgeCircuit (4 * s + 3) (interleavePos ω) := by
  have ⟨hlen4, hev, hnz, _⟩ := hc
  rcases hev with ⟨L, hLlen⟩
  have hlen : ω.length = 2 * L := by omega
  have hL2 : 2 ≤ L := by omega
  have hlen_u : (interleavePos ω).length = 2 * (2 * L) := by rw [interleavePos_length, hlen]
  have hnz_u : ∀ x ∈ interleavePos ω, x ≠ 0 := by
    intro x hx
    rcases mem_interleavePos ω x hx with rfl | rfl | hm
    · exact one_ne_zero
    · exact neg_ne_zero.2 one_ne_zero
    · exact hnz x hm
  rw [zeroEdgeCircuit_iff_rhoZ (by omega) hL2 hlen hnz] at hc
  rcases hc with ⟨hU0, hWt0, hUt0, h1, h2, h3, h4⟩
  rw [zeroEdgeCircuit_iff_rhoZ (by omega) (by omega) hlen_u hnz_u]
  rcases rho_interleavePos_all (by omega : 1 ≤ L) hlen with
    ⟨hE_u, hO_u, hE_t, hO_t, hE_td, hO_td, hE_d, hO_d⟩
  -- Helper lemmas unpacking `hc` into `rho` for natural indices
  have hw_zero : ∀ r : ℕ, 4 * (L - 1 - r) + 1 < 2 * s → r ≤ L - 1 → rho r ω = 0 := by
    intro r hr hle
    have h := h1 (L - 1 - r) hr
    rwa [show (L : ℤ) - 1 - ↑(L - 1 - r) = ↑r by omega, rhoZ_ofNat] at h
  have hwt_zero : ∀ r : ℕ, (r = L - 1 ∨ (r + 2 ≤ L ∧ 4 * (L - 2 - r) + 2 < 2 * s)) →
      rho r ω.tail = 0 := by
    intro r hr
    rcases hr with rfl | ⟨hle, hlt⟩
    · rwa [show (L : ℤ) - 1 = ↑(L - 1) by omega, rhoZ_ofNat] at hWt0
    · have h := h2 (L - 2 - r) hlt
      rwa [show (L : ℤ) - 2 - ↑(L - 2 - r) = ↑r by omega, rhoZ_ofNat] at h
  have hwd_zero : ∀ r : ℕ, (r = L - 1 ∨ (r + 2 ≤ L ∧ 4 * (L - 2 - r) + 3 < 2 * s)) →
      rho r ω.dropLast = 0 := by
    intro r hr
    rcases hr with rfl | ⟨hle, hlt⟩
    · rwa [show (L : ℤ) - 1 = ↑(L - 1) by omega, rhoZ_ofNat] at hU0
    · have h := h3 (L - 2 - r) hlt
      rwa [show (L : ℤ) - 2 - ↑(L - 2 - r) = ↑r by omega, rhoZ_ofNat] at h
  have hwtd_zero : ∀ r : ℕ, (r = L - 2 ∨ (r + 3 ≤ L ∧ 4 * (L - 3 - r) + 4 < 2 * s)) →
      rho r ω.tail.dropLast = 0 := by
    intro r hr
    rcases hr with rfl | ⟨hle, hlt⟩
    · rwa [show (L : ℤ) - 2 = ↑(L - 2) by omega, rhoZ_ofNat] at hUt0
    · have h := h4 (L - 3 - r) hlt
      rwa [show (L : ℤ) - 3 - ↑(L - 3 - r) = ↑r by omega, rhoZ_ofNat] at h
  -- Note: for `s` even (`2*w`) vs odd (`2*w - 1`), check every single condition!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `rhoZ (2*L - 1) u.dropLast = 0` (`2*(L-1) + 1`)
    rw [show ((2 * L : ℕ) : ℤ) - 1 = ↑(2 * (L - 1) + 1) by omega, rhoZ_ofNat, hO_d,
      hwd_zero (L - 1) (Or.inl rfl), hwt_zero (L - 1) (Or.inl rfl), add_zero, mul_zero]
  · -- `rhoZ (2*L - 1) u.tail = 0` (`2*(L-1) + 1`)
    rw [show ((2 * L : ℕ) : ℤ) - 1 = ↑(2 * (L - 1) + 1) by omega, rhoZ_ofNat, hO_t]
  · -- `rhoZ (2*L - 2) u.tail.dropLast = 0` (`2*(L-1)`)
    rw [show ((2 * L : ℕ) : ℤ) - 2 = ↑(2 * (L - 1)) by omega, rhoZ_ofNat, hE_td,
      hwt_zero (L - 1) (Or.inl rfl), mul_zero]
  · -- `4*j + 1 < 4*s + 3` (`j ≤ s`): `rhoZ (2*L - 1 - j) u = 0`
    intro j hj
    by_cases hneg : ((2 * L : ℕ) : ℤ) - 1 - j < 0
    · exact rhoZ_neg hneg _
    · set m := 2 * L - 1 - j
      rw [show ((2 * L : ℕ) : ℤ) - 1 - j = ↑m by omega, rhoZ_ofNat]
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [show m = 2 * r by omega, hE_u, hw_zero r (by omega) (by omega), mul_zero]
      · rw [hr, hO_u, hwt_zero r (by omega), mul_zero]
  · -- `4*j + 2 < 4*s + 3` (`j ≤ s`): `rhoZ (2*L - 2 - j) u.tail = 0`
    intro j hj
    by_cases hneg : ((2 * L : ℕ) : ℤ) - 2 - j < 0
    · exact rhoZ_neg hneg _
    · set m := 2 * L - 2 - j
      rw [show ((2 * L : ℕ) : ℤ) - 2 - j = ↑m by omega, rhoZ_ofNat]
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [show m = 2 * r by omega, hE_t, hwt_zero r (by omega), mul_zero]
      · rw [hr, hO_t]
  · -- `4*j + 3 < 4*s + 3` (`j < s`): `rhoZ (2*L - 2 - j) u.dropLast = 0`
    intro j hj
    by_cases hneg : ((2 * L : ℕ) : ℤ) - 2 - j < 0
    · exact rhoZ_neg hneg _
    · set m := 2 * L - 2 - j
      rw [show ((2 * L : ℕ) : ℤ) - 2 - j = ↑m by omega, rhoZ_ofNat]
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [show m = 2 * r by omega, hE_d]
        by_cases hr0 : r = 0
        · subst hr0
          rw [if_pos rfl, hw_zero 0 (by omega) (by omega), sub_zero, mul_zero]
        · rw [if_neg hr0, hw_zero r (by omega) (by omega),
            hwtd_zero (r - 1) (by omega), sub_zero, mul_zero]
      · rw [hr, hO_d, hwd_zero r (by omega), hwt_zero r (by omega), add_zero, mul_zero]
  · -- `4*j + 4 < 4*s + 3` (`j < s`): `rhoZ (2*L - 3 - j) u.tail.dropLast = 0`
    intro j hj
    by_cases hneg : ((2 * L : ℕ) : ℤ) - 3 - j < 0
    · exact rhoZ_neg hneg _
    · set m := 2 * L - 3 - j
      rw [show ((2 * L : ℕ) : ℤ) - 3 - j = ↑m by omega, rhoZ_ofNat]
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [show m = 2 * r by omega, hE_td, hwt_zero r (by omega), mul_zero]
      · rw [hr, hO_td, hwtd_zero r (by omega), mul_zero]

/-- **XCT Theorem 2(4) (characteristic-2 interleaving lift `D(4w, R) → D(8w + 4, R)`):**
when `(2 : R) = 0`, any zero-edge circuit `ω` of `D(4 * w, R)` (`w ≥ 1`) lifts via
`interleavePos ω` to a zero-edge circuit of `D(8 * w + 4, R)` of double the length! -/
theorem zeroEdgeCircuit_interleavePos_char2_8w_plus_4 {R : Type*} [CommRing R] [Nontrivial R]
    (hchar2 : (2 : R) = 0) {w : ℕ} (hw : 1 ≤ w) {ω : List R}
    (hc : ZeroEdgeCircuit (4 * w) ω) :
    ZeroEdgeCircuit (8 * w + 4) (interleavePos ω) := by
  -- By Lemma 4 (`s = 2 * w`), `interleavePos ω` already closes in `D(8 * w + 3, R)`!
  have h8w3 : ZeroEdgeCircuit (8 * w + 3) (interleavePos ω) := by
    simpa [show 4 * (2 * w) + 3 = 8 * w + 3 by omega] using
      zeroEdgeCircuit_interleavePos_4s_plus_3 (s := 2 * w) (by omega)
        (by simpa [show 2 * (2 * w) = 4 * w by omega] using hc)
  have ⟨hlen4, hev, hnz, _⟩ := hc
  rcases hev with ⟨L, hLlen⟩
  have hlen : ω.length = 2 * L := by omega
  have hL2 : 2 ≤ L := by omega
  have hlen_u : (interleavePos ω).length = 2 * (2 * L) := by rw [interleavePos_length, hlen]
  have hnz_u := h8w3.2.2.1
  rw [zeroEdgeCircuit_iff_rhoZ (by omega) hL2 hlen hnz] at hc
  rcases hc with ⟨hU0, hWt0, hUt0, h1, h2, h3, h4⟩
  rw [zeroEdgeCircuit_iff_rhoZ (by omega) (by omega) hlen_u hnz_u] at h8w3 ⊢
  rcases h8w3 with ⟨huU0, huWt0, huUt0, hu1, hu2, hu3, hu4⟩
  rcases rho_interleavePos_all (by omega : 1 ≤ L) hlen with
    ⟨_, _, _, _, _, _, hE_d, _⟩
  refine ⟨huU0, huWt0, huUt0, ?_, ?_, ?_, ?_⟩
  · intro j hj; exact hu1 j (by omega)
  · intro j hj; exact hu2 j (by omega)
  · -- Only ONE new coordinate: `4 * j + 3 < 8 * w + 4`, i.e., `j = 2 * w`!
    intro j hj
    by_cases hjlt : j < 2 * w
    · exact hu3 j (by omega)
    · have hjeq : j = 2 * w := by omega
      subst hjeq
      by_cases hneg : ((2 * L : ℕ) : ℤ) - 2 - (2 * w : ℕ) < 0
      · exact rhoZ_neg hneg _
      · -- Index is `2 * (L - 1 - w)` (even!): `hE_d` gives `rho (L - 2 - w) ω.tail.dropLast - rho (L - 1 - w) ω`
        have hwL : w + 1 ≤ L := by omega
        set r0 : ℕ := L - 1 - w
        rw [show ((2 * L : ℕ) : ℤ) - 2 - (2 * w : ℕ) = ↑(2 * r0) by omega, rhoZ_ofNat, hE_d]
        -- By `det (continuantMat ω) = X^(2*L)` at coefficient `2*L - w - 1` (just like XCT Thm 1!),
        -- we get `rho (L - 1 - w) ω + (if r0 = 0 then 0 else rho (r0 - 1) ω.tail.dropLast) = 0`!
        -- In char 2, `+` and `-` are identical!
        set M := continuantMat ω
        have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = X ^ (2 * L) := by
          have hd := continuantMat_det ω
          rw [Matrix.det_fin_two, hlen] at hd
          rw [pow_mul, neg_sq, ← pow_mul] at hd
          exact hd
        have hcoeff := congrArg (fun p : Polynomial R => p.coeff (2 * L - w - 1)) hdet
        have hrhs : (X ^ (2 * L) : Polynomial R).coeff (2 * L - w - 1) = 0 := by
          rw [coeff_X_pow]; exact if_neg (by omega)
        rw [hrhs, coeff_sub] at hcoeff
        have hne_w : ω ≠ [] := by intro h; simp [h] at hlen; omega
        have hw2 : 2 ≤ ω.length := by omega
        have hM00 : ∀ a, (M 0 0).coeff a = rho a ω := fun a => by
          simp [M, continuantMat_00, contPoly_coeff]
        have hM11 : ∀ b, (M 1 1).coeff b = if b = 0 then 0 else rho (b - 1) ω.tail.dropLast := by
          intro b; simp only [M, continuantMat_11 hw2]
          cases b with | zero => simp | succ b => simp [contPoly_coeff]
        have hM01 : ∀ a, (M 0 1).coeff a = if a = 0 then 0 else rho (a - 1) ω.dropLast := by
          intro a; simp only [M, continuantMat_01 hne_w]
          cases a with | zero => simp | succ a => simp [contPoly_coeff]
        have hM10 : ∀ b, (M 1 0).coeff b = rho b ω.tail := fun b => by
          simp [M, continuantMat_10 hne_w, contPoly_coeff]
        have hterm2 : (M 0 1 * M 1 0).coeff (2 * L - w - 1) = 0 := by
          rw [coeff_mul]
          apply Finset.sum_eq_zero
          intro x hx
          rw [Finset.mem_antidiagonal] at hx
          by_cases ha : L < x.1
          · rw [hM01, if_neg (by omega), rho_eq_zero_of_lt _ _ (by simp [hlen]; omega), zero_mul]
          · by_cases hb_hi : L - 1 < x.2
            · rw [hM10, rho_eq_zero_of_lt _ _ (by simp [hlen]; omega), mul_zero]
            · by_cases hbe : x.2 = L - 1
              · rw [hM10, hbe]
                have := hWt0; rw [show (L : ℤ) - 1 = ↑(L - 1) by omega, rhoZ_ofNat] at this
                rw [this, mul_zero]
              · have hz := h2 (L - 2 - x.2) (by omega)
                rw [show (L : ℤ) - 2 - ↑(L - 2 - x.2) = ↑x.2 by omega, rhoZ_ofNat] at hz
                rw [hM10, hz, mul_zero]
        have hterm1 : (M 0 0 * M 1 1).coeff (2 * L - w - 1) =
            rho r0 ω + (if r0 = 0 then 0 else rho (r0 - 1) ω.tail.dropLast) := by
          rw [coeff_mul]
          have hmem1 : (r0, L) ∈ Finset.antidiagonal (2 * L - w - 1) := by
            rw [Finset.mem_antidiagonal]; omega
          have hmem2 : (L, r0) ∈ Finset.antidiagonal (2 * L - w - 1) := by
            rw [Finset.mem_antidiagonal]; omega
          have hne_pair : (r0, L) ≠ (L, r0) := by
            intro h; have := congrArg Prod.fst h; omega
          have hsum_pair :
              ∑ x ∈ Finset.antidiagonal (2 * L - w - 1), (M 0 0).coeff x.1 * (M 1 1).coeff x.2 =
                (M 0 0).coeff r0 * (M 1 1).coeff L + (M 0 0).coeff L * (M 1 1).coeff r0 := by
            rw [← Finset.sum_subset (s₁ := {(r0, L), (L, r0)})]
            · rw [Finset.sum_pair hne_pair]
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · intro x hx hnot
              rw [Finset.mem_antidiagonal] at hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              by_cases ha_hi : L < x.1
              · rw [hM00, rho_eq_zero_of_lt _ _ (by omega), zero_mul]
              · by_cases hb_hi : L < x.2
                · rw [hM11, if_neg (by omega),
                    rho_eq_zero_of_lt _ _ (by simp [hlen]; omega), mul_zero]
                · have ha_lt : x.1 < L := by
                    by_contra hge
                    have hae : x.1 = L := by omega
                    exact hnot.2 (Prod.ext hae (by omega))
                  have hb_lt : x.2 < L := by
                    by_contra hge
                    have hbe : x.2 = L := by omega
                    exact hnot.1 (Prod.ext (by omega) hbe)
                  have ha_ge : L - w ≤ x.1 := by omega
                  have hz := h1 (L - 1 - x.1) (by omega)
                  rw [show (L : ℤ) - 1 - ↑(L - 1 - x.1) = ↑x.1 by omega, rhoZ_ofNat] at hz
                  rw [hM00, hz, zero_mul]
          rw [hsum_pair, hM00 r0, hM11 L, if_neg (by omega),
            rho_half_even ω.tail.dropLast (L - 1) (by simp [hlen]; omega), mul_one,
            hM00 L, rho_half_even ω L hlen, one_mul, hM11 r0]
        rw [hterm1, hterm2, sub_zero] at hcoeff
        have hsub_eq_add : ∀ a b : R, a - b = a + b := fun a b => by
          linear_combination -b * hchar2
        rw [hsub_eq_add, add_comm (if r0 = 0 then 0 else rho (r0 - 1) ω.tail.dropLast), hcoeff, mul_zero]
  · intro j hj; exact hu4 j (by omega)

/-- **Proposition 10 of the companion paper (Unconditional `α = -1` prime-preserving interleaving
lift `prop:8w-lift`):**
Let `R` be an integral domain, `w ≥ 1`, `n = 2 * w + 1`, and let `g` be a nonzero tuple of length
`n` whose continuant matrix satisfies `M(g) 0 0 + M(g) 1 1 = C g.prod` (i.e. `(g, g)` is a
periodic `(4w + 2)`-circuit of `D(4w - 2, R)`). Then:
1. `rho w (g ++ g).dropLast = g.prod` and `rho w (g ++ g).tail = g.prod` (so `α = -1` holds
   unconditionally, with `g.prod ≠ 0`);
2. the signed interleaved tuple `interleaveLift (g ++ g)` (length `8w + 4`, entries in
   `{±1} ∪ {±g_j}`) is a zero-edge circuit of both `D(8w - 1, R)` and `D(8w, R)`;
3. consequently `HasExactGirth (DGraph (8w - 1) R) (8w + 4)` and
   `HasExactGirth (DGraph (8w) R) (8w + 4)`. -/
theorem prop_8w_lift {R : Type*} [CommRing R] [IsDomain R] {w : ℕ} (hw : 1 ≤ w)
    {g : List R} (hlen : g.length = 2 * w + 1) (hnz : ∀ x ∈ g, x ≠ 0)
    (htr : continuantMat g 0 0 + continuantMat g 1 1 = C g.prod) :
    rho w (g ++ g).dropLast = g.prod ∧
    rho w (g ++ g).tail = g.prod ∧
    g.prod ≠ 0 ∧
    ZeroEdgeCircuit (8 * w - 1) (interleaveLift (g ++ g)) ∧
    ZeroEdgeCircuit (8 * w) (interleaveLift (g ++ g)) ∧
    (∀ x ∈ interleaveLift (g ++ g), x = 1 ∨ x = -1 ∨ (∃ y ∈ g, x = y ∨ x = -y)) ∧
    HasExactGirth (DGraph (8 * w - 1) R) (8 * w + 4) ∧
    HasExactGirth (DGraph (8 * w) R) (8 * w + 4) := by
  set ω := g ++ g
  have hprod_nz : g.prod ≠ 0 := List.prod_ne_zero (fun h0 => hnz 0 h0 rfl)
  have hne_g : g ≠ [] := by intro h; simp [h] at hlen
  have hne_ω : ω ≠ [] := by intro h; have := congrArg List.length h; simp [ω, hlen] at this
  have hlen_ω : ω.length = 2 * (2 * w + 1) := by simp [ω, hlen]; omega
  -- Cayley–Hamilton: `M(g)^2 = C g.prod • M(g) + X^(2*w+1) • 1`
  set M := continuantMat g
  have hdet : M.det = -(X ^ (2 * w + 1)) := by
    rw [continuantMat_det, hlen]
    have hodd : Odd (2 * w + 1) := ⟨w, by omega⟩
    rw [neg_pow, hodd.neg_one_pow, neg_one_mul]
  have hM2 : continuantMat ω =
      C g.prod • M + (X : Polynomial R) ^ (2 * w + 1) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial R)) := by
    rw [continuantMat_append, mat2_cayley_hamilton M, htr, hdet, neg_smul, sub_neg_eq_add]
  -- (1) Off-diagonal coefficients: `rho w ω.dropLast = g.prod` and `rho w ω.tail = g.prod`
  have hrho_dl : rho w ω.dropLast = g.prod := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial R) => (A 0 1).coeff (w + 1)) hM2
    dsimp only [M] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      smul_eq_mul, mul_zero, add_zero, coeff_C_mul] at h
    rw [continuantMat_01 hne_ω, continuantMat_01 hne_g, coeff_X_mul, coeff_X_mul,
      contPoly_coeff, contPoly_coeff, rho_half_even g.dropLast w (by simp [hlen]),
      mul_one] at h
    exact h
  have hrho_tl : rho w ω.tail = g.prod := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial R) => (A 1 0).coeff w) hM2
    dsimp only [M] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      smul_eq_mul, mul_zero, add_zero, coeff_C_mul] at h
    rw [continuantMat_10 hne_ω, continuantMat_10 hne_g, contPoly_coeff, contPoly_coeff,
      rho_half_even g.tail w (by simp [hlen]), mul_one] at h
    exact h
  -- (2) `ω` closes in `D(4w - 2, R)` (which is `4*(w-1) + 2`), so `ω' = scaleAlt (-1) 1 ω` also closes!
  have hω_nz : ∀ x ∈ ω, x ≠ 0 := by
    intro x hx; rcases List.mem_append.1 hx with h | h <;> exact hnz x h
  have hω_circ : ZeroEdgeCircuit (4 * w - 2) ω := by
    have h := zeroEdgeCircuit_periodic_of_trace (s := w - 1) (by omega : g.length = 2 * (w - 1) + 3)
      hnz htr
    simpa [show 4 * (w - 1) + 2 = 4 * w - 2 by omega] using h
  set ω' := scaleAlt (-1 : R) 1 ω
  have hω'_len : ω'.length = 2 * (2 * w + 1) := by rw [scaleAlt_length, hlen_ω]
  have hω'_circ : ZeroEdgeCircuit (4 * w - 2) ω' :=
    (zeroEdgeCircuit_scaleAlt_iff (by omega) (neg_ne_zero.2 one_ne_zero) one_ne_zero
      (by omega) ⟨2 * w + 1, by omega⟩ hω_nz).2 hω_circ
  -- Apply Lemma 4 to `ω'` (`2 * s = 4 * w - 2`, `s = 2 * w - 1` → `4 * s + 3 = 8 * w - 1`)!
  have hlift_8wm1 : ZeroEdgeCircuit (8 * w - 1) (interleaveLift ω) := by
    rw [interleaveLift_eq_interleavePos_scaleAlt]
    have h := zeroEdgeCircuit_interleavePos_4s_plus_3 (s := 2 * w - 1) (by omega)
      (by simpa [show 2 * (2 * w - 1) = 4 * w - 2 by omega] using hω'_circ)
    simpa [show 4 * (2 * w - 1) + 3 = 8 * w - 1 by omega] using h
  -- Now upgrade from `8 * w - 1` to `8 * w` using `rho w ω'.dropLast + rho w ω'.tail = 0`!
  have hsum_zero : rho w ω'.dropLast + rho w ω'.tail = 0 := by
    rw [scaleAlt_dropLast, scaleAlt_tail]
    have hlen_dl : ω.dropLast.length = 4 * w + 1 := by simp [hlen_ω]; omega
    have hlen_tl : ω.tail.length = 4 * w + 1 := by simp [hlen_ω]; omega
    have hno : ¬ Even (4 * w + 1) := by intro ⟨m, hm⟩; omega
    rw [rho_scaleAlt (4 * w + 1) ω.dropLast (-1) 1 w hlen_dl,
      rho_scaleAlt (4 * w + 1) ω.tail 1 (-1) w hlen_tl]
    simp only [hno, ↓reduceIte, one_pow, mul_one, one_mul, hrho_dl, hrho_tl]
    have hd : (4 * w + 1) / 2 = 2 * w := by omega
    rw [hd, show 2 * w + 1 - w = (2 * w - w) + 1 by omega, pow_succ]
    ring
  have hlift_8w : ZeroEdgeCircuit (8 * w) (interleaveLift ω) := by
    have hlen_u : (interleaveLift ω).length = 2 * (4 * w + 2) := by
      rw [interleaveLift_length, hlen_ω]; omega
    have hnz_u := hlift_8wm1.2.2.1
    rw [zeroEdgeCircuit_iff_rhoZ (by omega) (by omega) hlen_u hnz_u] at hlift_8wm1 ⊢
    rcases hlift_8wm1 with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    refine ⟨a1, a2, a3, ?_, ?_, ?_, ?_⟩
    · intro j hj; exact a4 j (by omega)
    · intro j hj; exact a5 j (by omega)
    · -- Only one extra coordinate: `4 * j + 3 < 8 * w`, i.e. `j = 2 * w - 1`!
      intro j hj
      by_cases hjlt : j < 2 * w - 1
      · exact a6 j (by omega)
      · have hjeq : j = 2 * w - 1 := by omega
        subst hjeq
        rw [show ((4 * w + 2 : ℕ) : ℤ) - 2 - ↑(2 * w - 1) = ↑(2 * w + 1) by omega,
          rhoZ_ofNat, interleaveLift_eq_interleavePos_scaleAlt]
        rcases rho_interleavePos_all (L := 2 * w + 1) (by omega) hω'_len with
          ⟨_, _, _, _, _, _, _, hO_d⟩
        rw [hO_d w, hsum_zero, mul_zero]
    · intro j hj; exact a7 j (by omega)
  -- (3) Entry membership & exact girths
  have hmem : ∀ x ∈ interleaveLift ω, x = 1 ∨ x = -1 ∨ (∃ y ∈ g, x = y ∨ x = -y) := by
    intro x hx
    rcases mem_interleaveLift ω x hx with h | h | ⟨y, hy, hxy⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases List.mem_append.1 hy with hg | hg
      · exact Or.inr (Or.inr ⟨y, hg, hxy⟩)
      · exact Or.inr (Or.inr ⟨y, hg, hxy⟩)
  have hlen_lift : (interleaveLift ω).length = 8 * w + 4 := by
    rw [interleaveLift_length, hlen_ω]; omega
  have hw_odd : ClosedNBWalk (DGraph (8 * w - 1) R) (8 * w + 4) := by
    rw [← hlen_lift]; exact closedNBWalk_of_zeroEdgeCircuit (by omega) hlift_8wm1
  have hw_even : ClosedNBWalk (DGraph (8 * w) R) (8 * w + 4) := by
    rw [← hlen_lift]; exact closedNBWalk_of_zeroEdgeCircuit (by omega) hlift_8w
  have hge_odd : GirthAtLeast (DGraph (8 * w - 1) R) (8 * w + 4) := by
    have h := D_odd_girthAtLeast (k := 4 * w - 1) (by omega) R
    rw [show 2 * (4 * w - 1) + 1 = 8 * w - 1 by omega, show 2 * (4 * w - 1) + 6 = 8 * w + 4 by omega] at h
    exact h
  have hge_even : GirthAtLeast (DGraph (8 * w) R) (8 * w + 4) := by
    have h := D_even_girthAtLeast (k := 4 * w) (by omega) R
    rw [show 2 * (4 * w) = 8 * w by omega] at h
    exact h
  exact ⟨hrho_dl, hrho_tl, hprod_nz, hlift_8wm1, hlift_8w, hmem,
    hasExactGirth_of_closed_nb_walk_of_girthAtLeast hge_odd hw_odd,
    hasExactGirth_of_closed_nb_walk_of_girthAtLeast hge_even hw_even⟩

/-! ### Part 6: Theorem 7(b) — Doubly-Infinite Characteristic-2 Families & Dyadic Cascades -/

/-- Auxiliary polynomial `Ψ_r(τ, δ)` for the characteristic-2 Frobenius Cayley–Hamilton power
identity `P^(2^r - 1) = τ^(2^r - 1) • I + Ψ_r(τ, δ) • (P + τ • I)`. -/
def psiChar2 {α : Type*} [CommRing α] : ℕ → α → α → α
  | 0, _, _ => 0
  | r + 1, τ, δ => τ ^ (2 ^ (r + 1) - 2) + δ * (psiChar2 r τ δ) ^ 2

/-- Pure-kernel characteristic-2 Frobenius Cayley–Hamilton power identity (Eq. (14) of the
companion paper), valid for EVERY `2 × 2` matrix `P` over ANY commutative ring with `2 = 0`. -/
lemma mat2_pow_two_sub_one_char2 {α : Type*} [CommRing α] (h2 : (2 : α) = 0)
    (P : Matrix (Fin 2) (Fin 2) α) :
    ∀ r : ℕ,
      let τ := P 0 0 + P 1 1
      let δ := P.det
      P ^ (2 ^ r - 1) =
        τ ^ (2 ^ r - 1) • (1 : Matrix (Fin 2) (Fin 2) α) +
          psiChar2 r τ δ • (P + τ • (1 : Matrix (Fin 2) (Fin 2) α)) := by
  intro r
  dsimp only
  set τ := P 0 0 + P 1 1
  set δ := P.det
  let I : Matrix (Fin 2) (Fin 2) α := 1
  have htwo_M : ∀ A : Matrix (Fin 2) (Fin 2) α, A + A = 0 := fun A => by
    ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; linear_combination A i j * h2
  have hP_add_tau : P * (P + τ • I) = δ • I := by
    have hch := mat2_cayley_hamilton P
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) α => M i j) hch
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, τ, δ, I] at hij ⊢
    linear_combination hij + (τ * P i j - δ * (1 : Matrix (Fin 2) (Fin 2) α) i j) * h2
  have hV_sq : (P + τ • I) * (P + τ • I) = τ • (P + τ • I) + δ • I := by
    have h1 : (P + τ • I) * (P + τ • I) = P * (P + τ • I) + τ • (P + τ • I) := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [h1, hP_add_tau, add_comm]
  induction r with
  | zero =>
    simp [psiChar2]
  | succ r ih =>
    have hpow_ge : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
    have hpow_split : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + 1 + (2 ^ r - 1) := by
      rw [pow_succ]; omega
    have hP_2r : P ^ (2 ^ r) = τ ^ (2 ^ r - 1) • P + (δ * psiChar2 r τ δ) • I := by
      conv_lhs => rw [show 2 ^ r = (2 ^ r - 1) + 1 by omega]
      rw [pow_succ, ih, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      have hcomm : (P + τ • I) * P = δ • I := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        have h1 : P * P + τ • P = P * (P + τ • I) := by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
        rw [h1, hP_add_tau]
      rw [hcomm, smul_smul, mul_comm (psiChar2 r τ δ) δ]
    have hmul : P ^ (2 ^ (r + 1) - 1) = P ^ (2 ^ r) * P ^ (2 ^ r - 1) := by
      rw [← pow_add, show 2 ^ r + (2 ^ r - 1) = 2 ^ (r + 1) - 1 by rw [pow_succ]; omega]
    rw [hmul, hP_2r, ih]
    -- Expand `(τ^(2^r - 1) • P + (δ * Ψ) • I) * (τ^(2^r - 1) • I + Ψ • (P + τ • I))`
    have hexp :
        (τ ^ (2 ^ r - 1) • P + (δ * psiChar2 r τ δ) • I) *
          (τ ^ (2 ^ r - 1) • I + psiChar2 r τ δ • (P + τ • I)) =
        (τ ^ (2 ^ r - 1) * τ ^ (2 ^ r - 1)) • P +
          ((τ ^ (2 ^ r - 1) * psiChar2 r τ δ * δ) • I +
            (δ * psiChar2 r τ δ * τ ^ (2 ^ r - 1)) • I) +
          (δ * psiChar2 r τ δ * psiChar2 r τ δ) • (P + τ • I) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, hP_add_tau, smul_smul, add_assoc]
      simp only [I, Matrix.mul_one, Matrix.one_mul]
      have s1 : psiChar2 r τ δ * (τ ^ (2 ^ r - 1) * δ) = τ ^ (2 ^ r - 1) * psiChar2 r τ δ * δ := by ring
      have s2 : τ ^ (2 ^ r - 1) * (δ * psiChar2 r τ δ) = δ * psiChar2 r τ δ * τ ^ (2 ^ r - 1) := by ring
      have s3 : psiChar2 r τ δ * (δ * psiChar2 r τ δ) = δ * psiChar2 r τ δ * psiChar2 r τ δ := by ring
      rw [s1, s2, s3]
    rw [hexp]
    have hcancel : (τ ^ (2 ^ r - 1) * psiChar2 r τ δ * δ) • I +
        (δ * psiChar2 r τ δ * τ ^ (2 ^ r - 1)) • I = 0 := by
      rw [show δ * psiChar2 r τ δ * τ ^ (2 ^ r - 1) = τ ^ (2 ^ r - 1) * psiChar2 r τ δ * δ by ring]
      exact htwo_M _
    rw [hcancel, add_zero]
    have hP_decomp : P = τ • I + (P + τ • I) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(τ * I i j) * h2
    have hexp1 : τ ^ (2 ^ r - 1) * τ ^ (2 ^ r - 1) = τ ^ (2 ^ (r + 1) - 2) := by
      rw [← pow_add, show (2 ^ r - 1) + (2 ^ r - 1) = 2 ^ (r + 1) - 2 by rw [pow_succ]; omega]
    have hexp2 : τ ^ (2 ^ (r + 1) - 2) * τ = τ ^ (2 ^ (r + 1) - 1) := by
      rw [← pow_succ, show 2 ^ (r + 1) - 2 + 1 = 2 ^ (r + 1) - 1 by rw [pow_succ]; omega]
    rw [hexp1]
    conv_lhs => arg 1; rw [hP_decomp]
    rw [smul_add, smul_smul, hexp2, add_assoc, ← add_smul]
    congr 2
    simp only [psiChar2, sq]; ring

/-- Family 1 half-type `g^(a, b)(c) = [c] ++ 1^(2^a - 1) ++ (c + 1)^(2^b - 1)` (Eq. (7) of the
companion paper, length `2^a + 2^b - 1`). -/
def gChar2Fam1 {R : Type*} [CommRing R] (a b : ℕ) (c : R) : List R :=
  c :: (List.replicate (2 ^ a - 1) 1 ++ List.replicate (2 ^ b - 1) (c + 1))

/-- Family 2 half-type `g_iter^(a, b)(c) = ((1^(2^a - 1), c))^(2^b - 1) ++ [c + 1]` (Eq. (8) of
the companion paper, length `(2^b - 1) * 2^a + 1`). -/
def gChar2Fam2 {R : Type*} [CommRing R] (a b : ℕ) (c : R) : List R :=
  (List.replicate (2 ^ b - 1) (List.replicate (2 ^ a - 1) 1 ++ [c])).flatten ++ [c + 1]

lemma continuantMat_replicate {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    continuantMat (List.replicate m x) = (Umat x) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, continuantMat, ih, pow_succ']

lemma continuantMat_flatten_replicate {R : Type*} [CommRing R] (m : ℕ) (w : List R) :
    continuantMat (List.replicate m w).flatten = (continuantMat w) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [List.replicate_succ, List.flatten_cons, continuantMat_append, ih, pow_succ']

lemma gChar2Fam1_length {R : Type*} [CommRing R] (a b : ℕ) (c : R) (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    (gChar2Fam1 a b c).length = 2 ^ a + 2 ^ b - 1 := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  simp [gChar2Fam1]; omega

lemma gChar2Fam2_length {R : Type*} [CommRing R] (a b : ℕ) (c : R) (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    (gChar2Fam2 a b c).length = (2 ^ b - 1) * 2 ^ a + 1 := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
  simp [gChar2Fam2, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  exact Or.inl (by omega)

lemma gChar2Fam1_prod {R : Type*} [CommRing R] (a b : ℕ) (c : R) :
    (gChar2Fam1 a b c).prod = c * (c + 1) ^ (2 ^ b - 1) := by
  simp [gChar2Fam1, List.prod_append, List.prod_replicate]

lemma gChar2Fam2_prod {R : Type*} [CommRing R] (a b : ℕ) (c : R) :
    (gChar2Fam2 a b c).prod = c ^ (2 ^ b - 1) * (c + 1) := by
  simp [gChar2Fam2, List.prod_append, List.prod_flatten, List.map_replicate, List.prod_replicate]

/-- **Theorem 7(b), Family 1 trace identity**: over ANY commutative ring `R` with `(2 : R) = 0`,
for all `a, b ≥ 1` and `c : R`, `M(g^(a,b)(c)) 0 0 + M(g^(a,b)(c)) 1 1 = C (g^(a,b)(c).prod)`. -/
theorem char2_fam1_trace {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b : ℕ) (c : R) :
    continuantMat (gChar2Fam1 a b c) 0 0 + continuantMat (gChar2Fam1 a b c) 1 1 =
      C (gChar2Fam1 a b c).prod := by
  have h2p : (2 : Polynomial R) = 0 := by rw [← map_ofNat C 2, h2, map_zero]
  rw [gChar2Fam1_prod, gChar2Fam1, continuantMat, continuantMat_append, continuantMat_replicate,
    continuantMat_replicate]
  have h1 := mat2_pow_two_sub_one_char2 h2p (Umat (1 : R)) a
  have h2m := mat2_pow_two_sub_one_char2 h2p (Umat (c + 1)) b
  dsimp only at h1 h2m
  have htr1 : Umat (1 : R) 0 0 + Umat (1 : R) 1 1 = 1 := by simp [Umat_00, Umat_11]
  have htr2 : Umat (c + 1) 0 0 + Umat (c + 1) 1 1 = C (c + 1) := by simp [Umat_00, Umat_11]
  rw [htr1, one_pow, one_smul] at h1
  rw [htr2] at h2m
  rw [h1, h2m]
  set p1 := psiChar2 a (1 : Polynomial R) (Umat (1 : R)).det
  set p2 := psiChar2 b (C (c + 1)) (Umat (c + 1)).det
  set q2 := (C (c + 1)) ^ (2 ^ b - 1)
  have hcalc : (Umat c * ((1 + p1 • (Umat (1 : R) + 1)) * (q2 • 1 + p2 • (Umat (c + 1) + C (c + 1) • 1)))) 0 0 +
      (Umat c * ((1 + p1 • (Umat (1 : R) + 1)) * (q2 • 1 + p2 • (Umat (c + 1) + C (c + 1) • 1)))) 1 1 =
      C c * q2 := by
    simp only [mat2_mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Umat_00, Umat_01, Umat_10, Umat_11, smul_eq_mul, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, map_add, map_one]
    linear_combination
      (C c * p1 * q2 + C c * (C c + 1) * p2 + p1 * p2 * (2 * C c * (C c + 1) + (C c + 2) * X) +
        C c * p1 * p2 * X + p1 * q2 * X + p1 * p2 * X + p2 * X) * h2p
  rw [hcalc, map_mul, map_pow]

/-- **Theorem 7(b), Family 2 trace identity**: over ANY commutative ring `R` with `(2 : R) = 0`,
for all `a, b ≥ 1` and `c : R`,
`M(g_iter^(a,b)(c)) 0 0 + M(g_iter^(a,b)(c)) 1 1 = C (g_iter^(a,b)(c).prod)`. -/
theorem char2_fam2_trace {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b : ℕ) (c : R) :
    continuantMat (gChar2Fam2 a b c) 0 0 + continuantMat (gChar2Fam2 a b c) 1 1 =
      C (gChar2Fam2 a b c).prod := by
  have h2p : (2 : Polynomial R) = 0 := by rw [← map_ofNat C 2, h2, map_zero]
  rw [gChar2Fam2_prod, gChar2Fam2, continuantMat_append, continuantMat_flatten_replicate]
  set blk := List.replicate (2 ^ a - 1) (1 : R) ++ [c]
  set P := continuantMat blk
  have hP_eq : P = Umat c + psiChar2 a (1 : Polynomial R) (Umat (1 : R)).det •
      ((Umat (1 : R) + 1) * Umat c) := by
    simp only [P, blk, continuantMat_append, continuantMat_replicate, continuantMat, Matrix.mul_one]
    have h1 := mat2_pow_two_sub_one_char2 h2p (Umat (1 : R)) a
    dsimp only at h1
    have htr1 : Umat (1 : R) 0 0 + Umat (1 : R) 1 1 = 1 := by simp [Umat_00, Umat_11]
    rw [htr1, one_pow, one_smul] at h1
    rw [h1, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hP_tr : P 0 0 + P 1 1 = C c := by
    rw [hP_eq]
    simp only [mat2_mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Umat_00, Umat_01, Umat_10, Umat_11, smul_eq_mul, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, map_one]
    linear_combination (psiChar2 a (1 : Polynomial R) (Umat (1 : R)).det * (C c + X)) * h2p
  have hPb := mat2_pow_two_sub_one_char2 h2p P b
  dsimp only at hPb
  rw [hP_tr] at hPb
  have hU_sing : continuantMat [c + 1] = Umat (c + 1) := by simp [continuantMat]
  set p1 := psiChar2 a (1 : Polynomial R) (Umat (1 : R)).det
  set p2 := psiChar2 b (C c) P.det
  set q2 := (C c) ^ (2 ^ b - 1)
  rw [hU_sing, hPb, hP_eq]
  have hcalc :
      ((q2 • 1 + p2 • (Umat c + p1 • ((Umat (1 : R) + 1) * Umat c) + C c • 1)) * Umat (c + 1)) 0 0 +
      ((q2 • 1 + p2 • (Umat c + p1 • ((Umat (1 : R) + 1) * Umat c) + C c • 1)) * Umat (c + 1)) 1 1 =
      q2 * C (c + 1) := by
    simp only [mat2_mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Umat_00, Umat_01, Umat_10, Umat_11, smul_eq_mul, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, map_add, map_one]
    linear_combination
      (C c * p2 * (C c + 1) + p2 * p1 * (C c * (C c + 1) + X) +
        C c * p2 * p1 * X + p2 * p1 * X + p2 * X) * h2p
  rw [hcalc, map_mul, map_pow]

/-- General characteristic-2 dyadic cascade from ANY periodic continuant witness `g` of odd length
`n = 2 * s + 3` (`s ≥ 1`) over an integral domain `R` with `(2 : R) = 0`:
for EVERY `t ≥ 1`, `D(2^t * n - 5, R)` and `D(2^t * n - 4, R)` both have exact girth `2^t * n`! -/
theorem char2_dyadic_cascade_of_periodic {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) = 0)
    {s : ℕ} (hs : 1 ≤ s) {g : List R} (hlen : g.length = 2 * s + 3) (hnz : ∀ x ∈ g, x ≠ 0)
    (htr : continuantMat g 0 0 + continuantMat g 1 1 = C g.prod) :
    ∀ t : ℕ, 1 ≤ t →
      HasExactGirth (DGraph (2 ^ t * (2 * s + 3) - 5) R) (2 ^ t * (2 * s + 3)) ∧
      HasExactGirth (DGraph (2 ^ t * (2 * s + 3) - 4) R) (2 ^ t * (2 * s + 3)) := by
  set n := 2 * s + 3 with hn_def
  -- Prove by induction on `t ≥ 1` that there exists a `ZeroEdgeCircuit (2^t * n - 4) ω` of length `2^t * n`
  have hcirc : ∀ t : ℕ, 1 ≤ t →
      ∃ ω : List R, ω.length = 2 ^ t * n ∧ ZeroEdgeCircuit (2 ^ t * n - 4) ω := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | ht1
      · refine ⟨g ++ g, by simp [hlen, hn_def]; omega, ?_⟩
        have h := zeroEdgeCircuit_periodic_of_trace hlen hnz htr
        rw [show 2 ^ 1 * n - 4 = 4 * s + 2 by omega]
        exact h
      · by_cases ht2 : t = 1
        · subst ht2
          -- Lift `t = 1 → t = 2` via Proposition 10 (`w = s + 1`, `4w - 2 = 4s + 2 → 8w = 8s + 8 = 4n - 4`)!
          have hp := prop_8w_lift (w := s + 1) (by omega) (by omega : g.length = 2 * (s + 1) + 1) hnz htr
          refine ⟨interleaveLift (g ++ g), ?_, ?_⟩
          · rw [interleaveLift_length]; simp [hlen, hn_def]; omega
          · rw [show 2 ^ 2 * n - 4 = 8 * (s + 1) by omega]
            exact hp.2.2.2.2.1
        · -- Lift `t → t + 1` (`t ≥ 2`, so `4 ∣ 2^t`) via char-2 XCT Theorem 2(4)!
          rcases ih ht1 with ⟨ω, hωlen, hωcirc⟩
          have hdvd4 : 4 ∣ 2 ^ t := by
            obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
            rw [pow_add]; exact ⟨2 ^ u, by ring⟩
          rcases hdvd4 with ⟨q, hq⟩
          have hq1 : 1 ≤ q := by
            have : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by omega); omega
          have hqn : 5 ≤ q * n := by
            have : 1 * 5 ≤ q * n := Nat.mul_le_mul hq1 (by omega); omega
          set w := q * n - 1
          have hw1 : 1 ≤ w := by omega
          have h4w : 4 * w = 2 ^ t * n - 4 := by
            have : 4 * (q * n) = 2 ^ t * n := by rw [hq]; ring
            omega
          have h8w4 : 8 * w + 4 = 2 ^ (t + 1) * n - 4 := by
            have : 8 * (q * n) = 2 ^ (t + 1) * n := by rw [pow_succ, hq]; ring
            omega
          have hnext := zeroEdgeCircuit_interleavePos_char2_8w_plus_4 h2 hw1 (h4w ▸ hωcirc)
          refine ⟨interleavePos ω, ?_, ?_⟩
          · rw [interleavePos_length, hωlen, pow_succ]; ring
          · rwa [h8w4] at hnext
  intro t ht
  rcases hcirc t ht with ⟨ω, hωlen, hωcirc⟩
  have h2t : 2 ≤ 2 ^ t := by
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht; omega
  have h2t_even : Even (2 ^ t) := by
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [pow_succ]; exact ⟨2 ^ u, by ring⟩
  rcases h2t_even with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by omega
  have hmn : 5 ≤ m * n := by
    have : 1 * 5 ≤ m * n := Nat.mul_le_mul hm1 (by omega); omega
  have h2tn : 2 ^ t * n = 2 * (m * n) := by rw [hm]; ring
  have hw_even : ClosedNBWalk (DGraph (2 ^ t * n - 4) R) (2 ^ t * n) := by
    have hw := closedNBWalk_of_zeroEdgeCircuit (by omega : 1 ≤ 2 ^ t * n - 4) hωcirc
    rwa [hωlen] at hw
  have hge_even : GirthAtLeast (DGraph (2 ^ t * n - 4) R) (2 ^ t * n) := by
    have h := D_even_girthAtLeast (k := m * n - 2) (by omega) R
    rw [show 2 * (m * n - 2) + 4 = 2 ^ t * n by omega, show 2 * (m * n - 2) = 2 ^ t * n - 4 by omega] at h
    exact h
  have hex_even := hasExactGirth_of_closed_nb_walk_of_girthAtLeast hge_even hw_even
  have hge_odd : GirthAtLeast (DGraph (2 ^ t * n - 5) R) (2 ^ t * n) := by
    have h := D_odd_girthAtLeast (k := m * n - 3) (by omega) R
    rw [show 2 * (m * n - 3) + 6 = 2 ^ t * n by omega, show 2 * (m * n - 3) + 1 = 2 ^ t * n - 5 by omega] at h
    exact h
  have hle_odd : GirthAtMost (DGraph (2 ^ t * n - 5) R) (2 ^ t * n) :=
    girthAtMost_of_le (by omega) (by omega) hex_even.girthAtMost
  exact ⟨hasExactGirth_of_le_ge hge_odd hle_odd, hex_even⟩

/-- **Theorem 7(b) of the companion paper (Doubly-infinite characteristic-2 families + dyadic
cascades, 100% unconditional in pure-kernel Lean 4):**
Over EVERY integral domain `R` of characteristic 2 containing an element `c ∉ {0, 1}` (in
particular every finite field `F_{2^m}` with `q = 2^m ≥ 4` and every infinite field of
characteristic 2), for EVERY `a, b ≥ 1` with `a + b ≥ 3` and EVERY dyadic cascade level `t ≥ 1`:
* Family 1 (`n₁ = 2^a + 2^b - 1`):
  `girth D(2^t * n₁ - 5, R) = girth D(2^t * n₁ - 4, R) = 2^t * n₁`;
* Family 2 (`n₂ = (2^b - 1) * 2^a + 1`):
  `girth D(2^t * n₂ - 5, R) = girth D(2^t * n₂ - 4, R) = 2^t * n₂`. -/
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
  have hcp1 : c + 1 ≠ 0 := by
    intro h; apply hc1
    linear_combination h - h2
  have h2a_ge : 2 ≤ 2 ^ a := by have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha; omega
  have h2b_ge : 2 ≤ 2 ^ b := by have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb; omega
  have h2a_even : Even (2 ^ a) := by
    obtain ⟨u, rfl⟩ : ∃ u, a = u + 1 := ⟨a - 1, by omega⟩; rw [pow_succ]; exact ⟨2 ^ u, by ring⟩
  have h2b_even : Even (2 ^ b) := by
    obtain ⟨u, rfl⟩ : ∃ u, b = u + 1 := ⟨b - 1, by omega⟩; rw [pow_succ]; exact ⟨2 ^ u, by ring⟩
  have hsum_ge6 : 6 ≤ 2 ^ a + 2 ^ b := by
    by_cases ha2 : 2 ≤ a
    · have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha2; omega
    · have hb2 : 2 ≤ b := by omega
      have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb2; omega
  rcases h2a_even with ⟨ma, hma⟩
  rcases h2b_even with ⟨mb, hmb⟩
  constructor
  · -- Family 1: `n₁ = 2^a + 2^b - 1 = 2 * (ma + mb - 2) + 3`
    have hs1 : 1 ≤ ma + mb - 2 := by omega
    have hn1 : 2 ^ a + 2 ^ b - 1 = 2 * (ma + mb - 2) + 3 := by omega
    have hnz1 : ∀ x ∈ gChar2Fam1 a b c, x ≠ 0 := by
      intro x hx
      simp only [gChar2Fam1, List.mem_cons, List.mem_append, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hc0
      · exact one_ne_zero
      · exact hcp1
    have hres := char2_dyadic_cascade_of_periodic h2 hs1
      (by rw [gChar2Fam1_length a b c ha hb, hn1]) hnz1 (char2_fam1_trace h2 a b c)
    rw [hn1]; exact hres
  · -- Family 2: `n₂ = (2^b - 1) * 2^a + 1 = 2 * ((2^b - 1) * ma - 1) + 3`
    have hge5 : 5 ≤ (2 ^ b - 1) * 2 ^ a + 1 := by
      by_cases ha2 : 2 ≤ a
      · have h4 : 4 ≤ 2 ^ a := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) ha2; omega
        have : 1 * 4 ≤ (2 ^ b - 1) * 2 ^ a := Nat.mul_le_mul (by omega) h4
        omega
      · have hb2 : 2 ≤ b := by omega
        have h4 : 4 ≤ 2 ^ b := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hb2; omega
        have : 3 * 2 ≤ (2 ^ b - 1) * 2 ^ a := Nat.mul_le_mul (by omega) h2a_ge
        omega
    have hmul_even : (2 ^ b - 1) * 2 ^ a = 2 * ((2 ^ b - 1) * ma) := by rw [hma]; ring
    have hs2 : 1 ≤ (2 ^ b - 1) * ma - 1 := by omega
    have hn2 : (2 ^ b - 1) * 2 ^ a + 1 = 2 * ((2 ^ b - 1) * ma - 1) + 3 := by omega
    have hnz2 : ∀ x ∈ gChar2Fam2 a b c, x ≠ 0 := by
      intro x hx
      simp only [gChar2Fam2, List.mem_append, List.mem_flatten, List.mem_replicate,
        List.mem_singleton] at hx
      rcases hx with ⟨l, ⟨_, rfl⟩, hl⟩ | rfl
      · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hl
        rcases hl with ⟨_, rfl⟩ | rfl
        · exact one_ne_zero
        · exact hc0
      · exact hcp1
    have hres := char2_dyadic_cascade_of_periodic h2 hs2
      (by rw [gChar2Fam2_length a b c ha hb, hn2]) hnz2 (char2_fam2_trace h2 a b c)
    rw [hn2]; exact hres

/-- Finite-field corollary of **Theorem 7(b)**: for EVERY finite field `F` of characteristic 2
with `|F| ≥ 4` (i.e. `q = 2^m ≥ 4`), every `a, b ≥ 1` with `a + b ≥ 3`, and every `t ≥ 1`. -/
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
  classical
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
    have : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨c, _, hnot⟩
  have hc0 : c ≠ 0 := fun h => hnot (by simp [h])
  have hc1 : c ≠ 1 := fun h => hnot (by simp [h])
  exact thm7b_char2_families_dyadic h2 hc0 hc1 ha hb hab

end LazebnikUstimenko
