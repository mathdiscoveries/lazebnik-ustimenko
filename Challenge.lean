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

/-!
# Palomar Challenge: Cycles and Exact Girths in Lazebnik–Ustimenko Graphs `D(k, q)`

Self-contained Lean 4 + Mathlib statements (zero `by` tactic blocks inside any
definition; zero `sorry` in `Solution`, zero `native_decide`, standard axioms
only) comparing ALL 8 main results of the companion paper (version 4):
7 unconditionally proved in pure-kernel Lean 4 (`Theorem 5(a)`, `Theorem 5(b)`,
`Theorem 7`, `Theorem 9`, `Proposition 10`, `Theorem 11(a)`, `Proposition 13`),
plus the 8th (`Theorem 11(b)`) in explicit conditional form from its 5 atomic
external exhaustive-search lower bounds (`R19_4_2_BFSLowerBounds`).
-/

@[expose] public section

namespace LazebnikUstimenkoChallenge

/-- Vertices of `D(k, F)`: `Sum.inl p` is a point and `Sum.inr l` is a line. -/
abbrev Vertex (k : ℕ) (F : Type*) := (Fin k → F) ⊕ (Fin k → F)

/-- Right-hand side `fᵢ(p, l)` of the DS28 Section 6.1 working equations for `D(k, F)`. -/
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

/-- Point-line adjacency in `D(k, F)`. -/
def PLAdj (k : ℕ) (F : Type*) [CommRing F] (p l : Fin k → F) : Prop :=
  ∀ (j : Fin k), 1 ≤ j.val → p j + l j = rhsD p l j

/-- Bipartite adjacency relation of `D(k, F)`. -/
def AdjD (k : ℕ) (F : Type*) [CommRing F] : Vertex k F → Vertex k F → Prop
  | Sum.inl p, Sum.inr l => PLAdj k F p l
  | Sum.inr l, Sum.inl p => PLAdj k F p l
  | _, _ => False

/-- The Lazebnik–Ustimenko bipartite graph `D(k, F)` (working equations). -/
def DGraph (k : ℕ) (F : Type*) [CommRing F] : SimpleGraph (Vertex k F) where
  Adj := AdjD k F
  symm := ⟨fun u v h => match u, v, h with
    | Sum.inl _, Sum.inr _, h => h
    | Sum.inr _, Sum.inl _, h => h⟩
  loopless := ⟨fun u h => match u, h with
    | Sum.inl _, h => h
    | Sum.inr _, h => h⟩

/-- Right-hand side of the original DS28 minus-sign equations for `D(k, F)`. -/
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

/-- Point-line adjacency in the original minus-sign representation of `D(k, F)`. -/
def PLAdjOrig (k : ℕ) (F : Type*) [CommRing F] (p l : Fin k → F) : Prop :=
  ∀ (j : Fin k), 1 ≤ j.val → p j + l j = rhsDOrig p l j

/-- Bipartite adjacency relation of the original minus-sign representation. -/
def AdjDOrig (k : ℕ) (F : Type*) [CommRing F] : Vertex k F → Vertex k F → Prop
  | Sum.inl p, Sum.inr l => PLAdjOrig k F p l
  | Sum.inr l, Sum.inl p => PLAdjOrig k F p l
  | _, _ => False

/-- The original minus-sign Lazebnik–Ustimenko graph as a `SimpleGraph`. -/
def DGraphOrig (k : ℕ) (F : Type*) [CommRing F] : SimpleGraph (Vertex k F) where
  Adj := AdjDOrig k F
  symm := ⟨fun u v h => match u, v, h with
    | Sum.inl _, Sum.inr _, h => h
    | Sum.inr _, Sum.inl _, h => h⟩
  loopless := ⟨fun u h => match u, h with
    | Sum.inl _, h => h
    | Sum.inr _, h => h⟩

/-- Sign factor `(-1) ^ ((j + 1) / 4)` realizing the isomorphism between the working and
original minus-sign representations. -/
def signFactor (F : Type*) [CommRing F] (j : ℕ) : F :=
  (-1 : F) ^ ((j + 1) / 4)

/-- Coordinatewise sign flip `v ↦ (j ↦ signFactor F j * v j)`. -/
def signFlipVec {k : ℕ} {F : Type*} [CommRing F] (v : Fin k → F) : Fin k → F :=
  fun j => signFactor F j.val * v j

/-- `HasCycleOfLen G m` asserts that `G` contains a simple cycle of exact length `m ≥ 3`. -/
def HasCycleOfLen {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (hm : 3 ≤ m) (v : Fin m → V), Function.Injective v ∧
    ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm)⟩)

/-- `GirthAtMost G m` asserts `G` contains a simple cycle of length `r` with `3 ≤ r ≤ m`. -/
def GirthAtMost {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ r, 3 ≤ r ∧ r ≤ m ∧ HasCycleOfLen G r

/-- `GirthAtLeast G m` asserts `G` has no simple cycle of length strictly less than `m`. -/
def GirthAtLeast {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ r, 3 ≤ r → r < m → ¬ HasCycleOfLen G r

/-- `HasExactGirth G m` asserts the girth of `G` is exactly `m`. -/
def HasExactGirth {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  GirthAtLeast G m ∧ HasCycleOfLen G m

/-- Admissible cycle parameter `c ∈ F` for the universal 14-cycle in `D(9, F)` and `D(10, F)`. -/
def Admissible {F : Type*} [Field F] (c : F) : Prop :=
  c ≠ 0 ∧ c ≠ 1 ∧ c + 1 ≠ 0 ∧ c ^ 2 + 2 * c - 1 ≠ 0

/-- Coordinate solver for the unique line with first coordinate `x` adjacent to
the point `p` in `D(k, F)` (the incidence equations solved in order). -/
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

/-- The unique line with first coordinate `x` adjacent to the point `p` in `D(k, F)`. -/
def stepLine {k : ℕ} {F : Type*} [CommRing F] (p : Fin k → F) (x : F) : Fin k → F :=
  fun j => stepLineCoord p x j.val j.isLt

/-- Coordinate solver for the unique point with first coordinate `x` adjacent to
the line `l` in `D(k, F)`. -/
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

/-- The unique point with first coordinate `x` adjacent to the line `l` in `D(k, F)`. -/
def stepPoint {k : ℕ} {F : Type*} [CommRing F] (l : Fin k → F) (x : F) : Fin k → F :=
  fun j => stepPointCoord l x j.val j.isLt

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

/-- Euler continuant polynomial `rho r w`: sum of products after deleting `r` disjoint adjacent
pairs from `w`. -/
def rho {R : Type*} [CommRing R] : ℕ → List R → R
  | 0, [] => 1
  | _ + 1, [] => 0
  | 0, [a] => a
  | _ + 1, [_] => 0
  | 0, a :: b :: ws => a * rho 0 (b :: ws)
  | r + 1, a :: b :: ws => a * rho (r + 1) (b :: ws) + rho r ws

/-- Step `2 × 2` continuant transfer matrix `[[C a, X], [1, 0]]` over `R[X]`. -/
noncomputable def Umat {R : Type*} [CommRing R] (a : R) :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then Polynomial.C a else Polynomial.X
    else
      if j.val = 0 then 1 else 0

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

/-- Proposition 10 positive interleaving lift: replaces each pair `(a, b)` by `(a, +1, b, -1)`. -/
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

/-- Atomic external exhaustive-search lower bounds for the 5 non-tight intervals of
Theorem 11(b) (`k = 27..30, 33..34, 36..39, 40..42, 43..48` over `ZMod 3`). -/
structure R19_4_2_BFSLowerBounds : Prop where
  k27_ge_36 : GirthAtLeast (DGraph 27 (ZMod 3)) 36
  k33_ge_40 : GirthAtLeast (DGraph 33 (ZMod 3)) 40
  k36_ge_48 : GirthAtLeast (DGraph 36 (ZMod 3)) 48
  k40_ge_50 : GirthAtLeast (DGraph 40 (ZMod 3)) 50
  k43_ge_52 : GirthAtLeast (DGraph 43 (ZMod 3)) 52

/-! ### Original v2 Compared Theorems (Preserved Identically) -/

/-- **Theorem 5(b) of the companion paper**: exact girth 14 for `D(9, F)` and `D(10, F)`
over every finite field with `|F| ≥ 4` (including characteristics 2 and 3; independently
covering the characteristic `p > 3` cases of Pikuta 2008, Theorem 2.2 with Xu, Cheng, and
Tang 2023, Theorem 1, and the `q ≡ 1 (mod 7)` case of Furedi et al. 1995, Theorem C). -/
theorem D9_D10_exact_girth_14_all_q_ge_4 (F : Type*) [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F) :
    HasExactGirth (DGraph 9 F) 14 ∧ HasExactGirth (DGraph 10 F) 14 := by
  sorry

/-- **Theorem 5(b) of the companion paper** in the original DS28 minus-sign model `DGraphOrig`. -/
theorem D9_D10_orig_exact_girth_14_all_q_ge_4 (F : Type*) [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F) :
    HasExactGirth (DGraphOrig 9 F) 14 ∧ HasExactGirth (DGraphOrig 10 F) 14 := by
  sorry

/-- **Theorem 5(b) of the companion paper**: direct `GaloisField p n` instantiation for every
prime power `p^n ≥ 4`. -/
theorem D9_D10_exact_girth_14_galoisField (p n : ℕ) [Fact p.Prime]
    (hn : n ≠ 0) (hq : 4 ≤ p ^ n) :
    HasExactGirth (DGraph 9 (GaloisField p n)) 14 ∧
    HasExactGirth (DGraph 10 (GaloisField p n)) 14 := by
  sorry

/-- **Theorem 5(b) of the companion paper**: explicit closure of the four empty DS28 Table 7
cells `(9, 27), (10, 27), (9, 32), (10, 32)`. -/
theorem DS28_table7_blank_cells_27_32 :
    HasExactGirth (DGraph 9 (GaloisField 3 3)) 14 ∧
    HasExactGirth (DGraph 10 (GaloisField 3 3)) 14 ∧
    HasExactGirth (DGraph 9 (GaloisField 2 5)) 14 ∧
    HasExactGirth (DGraph 10 (GaloisField 2 5)) 14 := by
  sorry

/-- **Theorem 5(b) of the companion paper**: at least two admissible 14-cycle parameters exist
in every finite field with `|F| ≥ 4`. -/
theorem card_admissible_ge_two_of_card_ge_four (F : Type*) [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F) :
    2 ≤ Nat.card {c : F // Admissible c} := by
  sorry

/-- **Proposition 13 of the companion paper (Independent Lean 4 Proof of the Complete Binary
Girth Law)**, originally proved by Cheng, Chen, and Tang (2014) (and quoted in Xu, Cheng, and
Tang 2023, Example 1): `girth D(k, 2) = 2^s` for every `s ≥ 3` and every `k ≥ 2` with
`2^(s-1) - 4 < k ≤ 2^s - 4`, proved independently here via an affine unipotent 4-step
operator over `ZMod 2`. -/
theorem D2_exact_girth_law {s k : ℕ} (hs : 3 ≤ s) (hk2 : 2 ≤ k)
    (hlo : 2 ^ (s - 1) - 4 < k) (hhi : k ≤ 2 ^ s - 4) :
    HasExactGirth (DGraph k (ZMod 2)) (2 ^ s) := by
  sorry

/-- **Proposition 13 of the companion paper**: independent Lean 4 proof of the binary girth law
in the original minus-sign model `DGraphOrig`. -/
theorem D2_exact_girth_orig_law {s k : ℕ} (hs : 3 ≤ s) (hk2 : 2 ≤ k)
    (hlo : 2 ^ (s - 1) - 4 < k) (hhi : k ≤ 2 ^ s - 4) :
    HasExactGirth (DGraphOrig k (ZMod 2)) (2 ^ s) := by
  sorry

/-- **Remark following Proposition 13 of the companion paper**: refutation of the Lazebnik,
Sun, and Wang (2017) / Lazebnik and Wang (2026) `2^{k-3} C_16` survey claim: for every `k ≥ 13`,
`D(k, 2)` has girth at least `32` and contains no 16-cycle (as already follows from Cheng,
Chen, and Tang 2014, Corollary 3, p. 34). -/
theorem D2_girth_gt_16_of_ge_13 {k : ℕ} (hk : 13 ≤ k) :
    GirthAtLeast (DGraph k (ZMod 2)) 32 ∧ ¬ HasCycleOfLen (DGraph k (ZMod 2)) 16 := by
  sorry

/-- **Theorem 11(a) of the companion paper (ternary highlights)**: exact girths of `D(k, 3)` at
`k ∈ {15, 16}` (20, attributed in DS28 Table 4 to Xu, Cheng, and Tang 2023), `{47, 48}` (52),
`{55, 56}` (60), `{79, 80}` (84), `99` (104), and `{103, 104}` (108, independently proving
Cheng, Chen, and Tang 2016). -/
theorem D3_exact_girths_highlights :
    HasExactGirth (DGraph 15 (ZMod 3)) 20 ∧ HasExactGirth (DGraph 16 (ZMod 3)) 20 ∧
    HasExactGirth (DGraph 47 (ZMod 3)) 52 ∧ HasExactGirth (DGraph 48 (ZMod 3)) 52 ∧
    HasExactGirth (DGraph 55 (ZMod 3)) 60 ∧ HasExactGirth (DGraph 56 (ZMod 3)) 60 ∧
    HasExactGirth (DGraph 79 (ZMod 3)) 84 ∧ HasExactGirth (DGraph 80 (ZMod 3)) 84 ∧
    HasExactGirth (DGraph 99 (ZMod 3)) 104 ∧
    HasExactGirth (DGraph 103 (ZMod 3)) 108 ∧ HasExactGirth (DGraph 104 (ZMod 3)) 108 := by
  sorry

/-- **Theorem 11(a) of the companion paper**: unconditional tightening of the first open
ternary dimension `k = 52`: `56 ≤ girth D(52, 3) ≤ 60`. -/
theorem D3_k52_bounds_56_60 :
    GirthAtLeast (DGraph 52 (ZMod 3)) 56 ∧ GirthAtMost (DGraph 52 (ZMod 3)) 60 := by
  sorry

/-! ### Theorem 5(a): Universal Girth Lower Bound and Sign-Model Equivalence -/

/-- **Theorem 5(a) of the companion paper (unified lower bound)**: over every integral domain
`F` and every `m ≥ 2`, `girth D(m, F) ≥ m + 5` (odd `m`) and `girth D(m, F) ≥ m + 4` (even `m`),
independently proving Lazebnik and Ustimenko (1995), Theorem 3.3 by adapting the auxiliary-graph
route of Taranchuk (2024), Theorems 2.3–2.4 to arbitrary integral domains. -/
theorem D_girthAtLeast_LU {m : ℕ} (hm : 2 ≤ m) (F : Type*) [CommRing F] [IsDomain F] :
    GirthAtLeast (DGraph m F) (if Odd m then m + 5 else m + 4) := by
  sorry

/-- **Theorem 5(a) of the companion paper (odd dimensions, both models)**: over every integral
domain `F` and every `k ≥ 1`, both `DGraph (2k + 1) F` and `DGraphOrig (2k + 1) F` have girth
at least `2k + 6`. -/
theorem D_odd_girth_lower_bound {k : ℕ} (hk : 1 ≤ k) (F : Type*) [CommRing F] [IsDomain F] :
    GirthAtLeast (DGraph (2 * k + 1) F) (2 * k + 6) ∧
    GirthAtLeast (DGraphOrig (2 * k + 1) F) (2 * k + 6) := by
  sorry

/-- **Theorem 5(a) of the companion paper (even dimensions, both models)**: over every integral
domain `F` and every `k ≥ 1`, both `DGraph (2k) F` and `DGraphOrig (2k) F` have girth at
least `2k + 4`. -/
theorem D_even_girth_lower_bound {k : ℕ} (hk : 1 ≤ k) (F : Type*) [CommRing F] [IsDomain F] :
    GirthAtLeast (DGraph (2 * k) F) (2 * k + 4) ∧
    GirthAtLeast (DGraphOrig (2 * k) F) (2 * k + 4) := by
  sorry

/-- **Theorem 5(a) of the companion paper (coordinate sign-flip equivalence)**: `PLAdj` and
`PLAdjOrig` are intertwined by `signFlipVec` over every commutative ring. -/
theorem plAdj_iff_plAdjOrig_signFlip {k : ℕ} {F : Type*} [CommRing F] (p l : Fin k → F) :
    PLAdj k F p l ↔ PLAdjOrig k F (signFlipVec p) (signFlipVec l) := by
  sorry

/-- **Theorem 5(a) of the companion paper (model isomorphism)**: the working and original
minus-sign graphs are isomorphic over every commutative ring. -/
theorem DGraph_iso_DGraphOrig_nonempty (k : ℕ) (F : Type*) [CommRing F] :
    Nonempty (DGraph k F ≃g DGraphOrig k F) := by
  sorry

/-! ### Full Theorem 5(b): Infinite Fields, Census, `F₃` Obstruction, and `D(11, F)` Sharpness -/

/-- **Theorem 5(b) of the companion paper (any field with an admissible parameter)**: both sign
models of `D(9, F)` and `D(10, F)` have exact girth 14. -/
theorem D9_D10_exact_girth_14_of_admissible (F : Type*) [Field F] {c : F}
    (hc : Admissible c) :
    HasExactGirth (DGraph 9 F) 14 ∧ HasExactGirth (DGraph 10 F) 14 ∧
    HasExactGirth (DGraphOrig 9 F) 14 ∧ HasExactGirth (DGraphOrig 10 F) 14 := by
  sorry

/-- **Theorem 5(b) of the companion paper (infinite fields)**: over every infinite field,
both sign models of `D(9, F)` and `D(10, F)` have exact girth 14. -/
theorem D9_D10_exact_girth_14_infinite (F : Type*) [Field F] [Infinite F] :
    HasExactGirth (DGraph 9 F) 14 ∧ HasExactGirth (DGraph 10 F) 14 ∧
    HasExactGirth (DGraphOrig 9 F) 14 ∧ HasExactGirth (DGraphOrig 10 F) 14 := by
  sorry

open scoped Classical in
/-- **Theorem 5(b) of the companion paper (exact parameter census)**: the number of admissible
parameters in a finite field `F` of order `q` is `q - 2` in characteristic 2, `q - 5` when
`2` is a nonzero square, and `q - 3` otherwise. -/
theorem card_admissible_exact (F : Type*) [Field F] [Fintype F] :
    Nat.card {c : F // Admissible c} =
      if (2 : F) = 0 then Fintype.card F - 2
      else if IsSquare (2 : F) then Fintype.card F - 5
      else Fintype.card F - 3 := by
  sorry

/-- **Theorem 5(b) of the companion paper (`F₃` sharpness)**: no element of `ZMod 3` is an
admissible parameter. -/
theorem no_admissible_zmod3 (c : ZMod 3) : ¬ Admissible c := by
  sorry

/-- **Theorem 5(b) of the companion paper (dimension-11 sharpness, working model)**: lifting
the 14-walk first coordinates from `(0)` in `D(11, F)` ends at a point whose 11th coordinate
is `c (c - 1) / (c² + 2c - 1) ≠ 0`, so the walk fails to close. -/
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
  sorry

/-- **Theorem 5(b) of the companion paper (dimension-11 sharpness, original minus-sign model)**:
the sign-flipped lifted 14-walk fails to close at coordinate 11 with the same nonzero residue. -/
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
  sorry

/-! ### Theorem 7: Twisted Half-Turn Law, Continuant Criterion, and Characteristic-2 Families -/

/-- **Theorem 7(a) of the companion paper (Twisted half-turn law, `2 × 2` continuant
criterion, and periodic rescaling)**: over any integral domain `R`, for `s ≥ 1` and any
nonzero tuple `ω` of length `4s + 6`, `D(4s + 1, R)` and `D(4s + 2, R)` have the same
zero-edge circuits, characterized by twisted half-turn symmetry and
`C A * M(g) 0 0 + C B * M(g) 1 1 = C (A * g.prod)`, and `(A, B)`-rescaling produces a
strictly periodic circuit `(g̃, g̃)`. The `s = 1` finite-field case (`k = 5, 6`, `q > 3`)
independently covers Xu, Cheng, and Tang (2023, *Discrete Math.*, Theorems 2–3) combined with
Xu, Cheng, and Tang (2023, *Finite Fields Appl.*, Theorem 1). -/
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
  sorry

/-- **Theorem 7(b) of the companion paper (doubly-infinite characteristic-2 families and
dyadic cascades)**: over every integral domain `R` of characteristic 2 with an element
`c ∉ {0, 1}`, for all `a, b ≥ 1` with `a + b ≥ 3` and every `t ≥ 1`, both
`n₁ = 2^a + 2^b - 1` and `n₂ = (2^b - 1) * 2^a + 1` yield exact girths `2^t * nᵢ` in
dimensions `2^t * nᵢ - 5` and `2^t * nᵢ - 4`. -/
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
  sorry

/-- **Theorem 7(b) of the companion paper (finite-field instantiation)**: exact girths for
both doubly-infinite families and all dyadic cascades `t ≥ 1` over every finite field `F` of
characteristic 2 with `|F| ≥ 4`. -/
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
  sorry

/-! ### Proposition 10: Prime-Preserving `α = -1` Interleaving Lift -/

/-- **Proposition 10 of the companion paper**: over any integral domain `R`, every periodic
continuant witness `g` of length `2w + 1` (`w ≥ 1`) satisfies `rho w (g ++ g).dropLast = g.prod`,
`rho w (g ++ g).tail = g.prod` (`α = -1`), and lifts via `interleaveLift (g ++ g)` (with entries
in `{±1} ∪ {±g_j}`) to exact girth `8w + 4` in `D(8w - 1, R)` and `D(8w, R)`. -/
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
  sorry

/-- **Proposition 10 of the companion paper (positive interleaving lift)**: over any
nontrivial commutative ring `R`, for `s ≥ 1` every zero-edge circuit `ω` of `D(2s, R)`
lifts via `interleavePos ω` to a zero-edge circuit of `D(4s + 3, R)`; when `(2 : R) = 0`
and `2s = 4w`, also of `D(8w + 4, R)`. -/
theorem prop10_positive_interleave_lift {R : Type*} [CommRing R] [Nontrivial R] :
    (∀ {s : ℕ}, 1 ≤ s → ∀ {ω : List R}, ZeroEdgeCircuit (2 * s) ω →
      ZeroEdgeCircuit (4 * s + 3) (interleavePos ω)) ∧
    ((2 : R) = 0 → ∀ {w : ℕ}, 1 ≤ w → ∀ {ω : List R}, ZeroEdgeCircuit (4 * w) ω →
      ZeroEdgeCircuit (8 * w + 4) (interleavePos ω)) := by
  sorry

/-- **Proposition 10 of the companion paper (`3`-smooth lift corollary)**: over every integral
domain `R` with `(2 : R) ≠ 0` and `(3 : R) ≠ 0`, exact girths hold at all 12 lifted dimensions
`k ∈ {31, 32, 39, 40, 47, 48, 55, 56, 67, 83, 99, 115}` (independently covering the
`(55, 29), (56, 29), (83, 43)` cases of Zhang, Cheng, Tang, and Xu 2026, Theorem 3). -/
theorem prop10_three_smooth_lifts (R : Type*) [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) :
    HasExactGirth (DGraph 31 R) 36 ∧ HasExactGirth (DGraph 32 R) 36 ∧
    HasExactGirth (DGraph 39 R) 44 ∧ HasExactGirth (DGraph 40 R) 44 ∧
    HasExactGirth (DGraph 47 R) 52 ∧ HasExactGirth (DGraph 48 R) 52 ∧
    HasExactGirth (DGraph 55 R) 60 ∧ HasExactGirth (DGraph 56 R) 60 ∧
    HasExactGirth (DGraph 67 R) 72 ∧ HasExactGirth (DGraph 83 R) 88 ∧
    HasExactGirth (DGraph 99 R) 104 ∧ HasExactGirth (DGraph 115 R) 120 := by
  sorry

/-! ### Theorem 9: Conjecture 46 Across `k ≤ 27`, Lifts Through `115`, `k = 17, 18`, and `k = 28` -/

/-- **Theorem 9(a) of the companion paper (finite fields `|F| ≥ 4`)**: `D(k, F)` attains
its conjectured exact girth `g_k` at all 21 base and lifted dimensions
`k ∈ {11, 12, 13, 14, 19, 20, 21, 22, 25, 26, 27, 31, 32, 43, 47, 48, 55, 56, 67, 99, 115}`
over every finite field `F` with `|F| ≥ 4`. -/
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
  sorry

/-- **Theorem 9(a) of the companion paper (infinite fields)**: same 21 exact girths over
every infinite field `F`. -/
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
  sorry

/-- **Theorem 9(b) of the companion paper**: `girth D(17, F) = girth D(18, F) = 22` holds
for every finite field `F` with `|F| ≥ 4` except possibly `|F| = 3^m` with `Nat.Coprime m 30`. -/
theorem thm9b_k17_k18_except_gcd_30 (F : Type*) [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F)
    (hnot : ¬ ((3 : F) = 0 ∧ ∃ m : ℕ, Fintype.card F = 3 ^ m ∧ Nat.Coprime m 30)) :
    HasExactGirth (DGraph 17 F) 22 ∧ HasExactGirth (DGraph 18 F) 22 := by
  sorry

/-- **Theorem 9(c) of the companion paper (binary `k = 28`)**: the all-ones tuple `(1)^32` is
a zero-edge circuit of `D(28, ZMod 2)` and `D(28, ZMod 2)` has exact girth 32. -/
theorem thm9c_D28_binary :
    ZeroEdgeCircuit 28 (List.replicate 32 (1 : ZMod 2)) ∧
    HasExactGirth (DGraph 28 (ZMod 2)) 32 := by
  sorry

/-- **Theorem 9(c) of the companion paper (`k = 28` modulo-3 exhaustion)**: the antiperiodic
continuant equation `M(b) 0 0 - M(b) 1 1 = C b.prod` has zero solutions in `(ZMod 3ˣ)^16`. -/
theorem thm9c_k28_no_mod3_unit_solution (b : List (ZMod 3)) (hlen : b.length = 16)
    (hnz : ∀ x ∈ b, x ≠ 0) :
    continuantMat b 0 0 - continuantMat b 1 1 ≠ Polynomial.C b.prod := by
  sorry

/-- **Theorem 9(c) of the companion paper (ring-homomorphism obstruction)**: for any
commutative ring `R`, `φ : R →+* ZMod 3`, and length-16 antiperiodic `k = 28` solution `b`,
`φ b.prod = 0`. -/
theorem thm9c_k28_ring_obstruction {R : Type*} [CommRing R] (φ : R →+* ZMod 3)
    (b : List R) (hlen : b.length = 16)
    (hsol : continuantMat b 0 0 - continuantMat b 1 1 = Polynomial.C b.prod) :
    φ b.prod = 0 := by
  sorry

/-- **Theorem 9(c) of the companion paper (integer divisibility obstruction)**: every
integer length-16 antiperiodic `k = 28` continuant solution satisfies `(3 : ℤ) ∣ b.prod`. -/
theorem thm9c_k28_int_dvd_three (b : List ℤ) (hlen : b.length = 16)
    (hsol : continuantMat b 0 0 - continuantMat b 1 1 = Polynomial.C b.prod) :
    (3 : ℤ) ∣ b.prod := by
  sorry

/-- **Theorem 9(c) of the companion paper (arithmetic only)**: the closed-form evaluations
`(2s + 2) - ∑_{r=1}^{s} 2r = (s + 1)(2 - s)`, `(2s + 3) - ∑_{j=0}^{s} (2j + 1) = 2 - s²`, and
`8 · (-5) = -40`. That these are the variable-minus-degree exponents `χ_{4s}`, `χ_{4s+2}` of
the `k = 4s` and `k = 4s + 2` continuant circuit systems is shown in the written proof, not in
Lean. -/
theorem thm9c_variety_exponents :
    (∀ s : ℕ, (2 * (s : ℤ) + 2) - ∑ r ∈ Finset.Icc 1 s, (2 * (r : ℤ)) = ((s : ℤ) + 1) * (2 - s)) ∧
    (∀ s : ℕ, (2 * (s : ℤ) + 3) - ∑ j ∈ Finset.range (s + 1), (2 * (j : ℤ) + 1) = 2 - (s : ℤ) ^ 2) ∧
    ((7 : ℤ) + 1) * (2 - 7) = -40 := by
  sorry

/-! ### Full Theorem 11(a) and Conditional Theorem 11(b) -/

/-- **Theorem 11(a) of the companion paper (remaining 16 exact ternary girths)**: together
with `D3_exact_girths_highlights`, completes all 27 unconditional exact ternary girths
`D(k, 3) = g_k` at `k = 2, 3, 7, 8, 13, 14, 19, 23, 24, 31, 32, 35, 49, 50, 51, 67`. -/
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
  sorry

/-- **Theorem 11(a) of the companion paper (ternary upper bounds)**:
`girth D(30, 3) ≤ 36`, `girth D(34, 3) ≤ 40`, `girth D(39, 3) ≤ 48`, and `girth D(42, 3) ≤ 50`
(the fifth upper bound `girth D(48, 3) ≤ 52` is part of `D3_exact_girths_highlights`). -/
theorem D3_upper_bounds_30_34_39_42 :
    GirthAtMost (DGraph 30 (ZMod 3)) 36 ∧ GirthAtMost (DGraph 34 (ZMod 3)) 40 ∧
    GirthAtMost (DGraph 39 (ZMod 3)) 48 ∧ GirthAtMost (DGraph 42 (ZMod 3)) 50 := by
  sorry

/-- **Theorem 11(b) of the companion paper (CONDITIONAL on 5 external search lower bounds)**:
the five non-tight lower bounds in `R19_4_2_BFSLowerBounds` (established externally by
exhaustive search in the companion paper) are explicit hypotheses here, not proved in Lean.
From them, Lean's upper-bound witnesses and covering monotonicity yield exact girths for
all 19 dimensions in `k ∈ {27..30, 33..34, 36..48}`. -/
theorem R19_4_2_exact_table_from_bfs (hbfs : R19_4_2_BFSLowerBounds) :
    (∀ k, 27 ≤ k → k ≤ 30 → HasExactGirth (DGraph k (ZMod 3)) 36) ∧
    (∀ k, 33 ≤ k → k ≤ 34 → HasExactGirth (DGraph k (ZMod 3)) 40) ∧
    (∀ k, 36 ≤ k → k ≤ 39 → HasExactGirth (DGraph k (ZMod 3)) 48) ∧
    (∀ k, 40 ≤ k → k ≤ 42 → HasExactGirth (DGraph k (ZMod 3)) 50) ∧
    (∀ k, 43 ≤ k → k ≤ 48 → HasExactGirth (DGraph k (ZMod 3)) 52) := by
  sorry

end LazebnikUstimenkoChallenge
