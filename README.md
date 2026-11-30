# Cycles and Exact Girths in Lazebnik–Ustimenko Graphs `D(k, q)`: Lean 4 + Mathlib Formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490751.svg)](https://doi.org/10.5281/zenodo.24490751)

Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) formalization (378 audited declarations across 7 modules, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Quot.sound`, `Classical.choice` only) covering all 8 main results of the companion paper (*Cycles and Exact Girths in Lazebnik–Ustimenko Graphs*, version 4): **7 of 8 main results are proved and compared unconditionally in pure-kernel Lean 4**, and **the 8th (`Theorem 11(b)`) is proved and compared conditionally** from its 5 atomic external exhaustive-search lower bounds.

Companion paper, interactive Proof Blueprint, and verification archive:
<https://mathdiscoveries.org/results/lazebnik-ustimenko>

## Compared Theorems (`Challenge.lean` / `Solution.lean`, 38 declarations)

### Theorem 5(a) — Universal Lower Bound and Sign-Model Equivalence
Independently proves the girth lower bound of Lazebnik and Ustimenko (*Discrete Appl. Math.* **60** (1995), 275–284, Theorem 3.3) over arbitrary integral domains by adapting the auxiliary-graph argument of Taranchuk (*Discrete Math.* **347** (2024), 113705), and independently proves the `a_i = ±1` coordinate sign-flip isomorphism of Lazebnik, Sun, and Wang (*Lect. Notes Semin. Interdiscip. Mat.* **14** (2017), Section 6.1, Proposition 2, restated as DS28 Proposition 38) over every commutative ring:
- `D_girthAtLeast_LU`, `D_odd_girth_lower_bound`, `D_even_girth_lower_bound` — `girth D(m, F) ≥ m + 5` (odd `m`) and `m + 4` (even `m`) in both sign models over every integral domain.
- `plAdj_iff_plAdjOrig_signFlip`, `DGraph_iso_DGraphOrig_nonempty` — explicit coordinate sign-flip equivalence and graph isomorphism `DGraph k F ≃g DGraphOrig k F`.

### Theorem 5(b) — Exact Girth 14 in Dimensions 9 and 10
Independently covers Pikuta (2008, Theorem 2.2) with Xu–Cheng–Tang (2023, Theorem 1) for `p > 3` and Füredi et al. (1995, Theorem C) for `q ≡ 1 (mod 7)`, and settles characteristics 2 and 3 (`|F| ≥ 4`) and all infinite fields:
- `D9_D10_exact_girth_14_all_q_ge_4`, `D9_D10_orig_exact_girth_14_all_q_ge_4`, `D9_D10_exact_girth_14_galoisField`, `DS28_table7_blank_cells_27_32`, `card_admissible_ge_two_of_card_ge_four`
- `D9_D10_exact_girth_14_of_admissible`, `D9_D10_exact_girth_14_infinite`, `card_admissible_exact`, `no_admissible_zmod3`, `walk14_D11_fails_closure`, `walk14_D11_orig_fails_closure`

### Theorem 7 — Twisted Half-Turn Law, Continuant Criterion, and Characteristic-2 Families
- `half_turn_law_and_rescale` — bidirectional twisted half-turn law, `2 × 2` continuant matrix criterion, `D(4s + 1) ↔ D(4s + 2)` circuit equivalence, and periodic rescaling over every integral domain (its `s = 1`, `k = 5, 6` finite-field case independently covers Xu–Cheng–Tang 2023 *Discrete Math.* Theorems 2–3 with Xu–Cheng–Tang 2023 *Finite Fields Appl.* Theorem 1).
- `thm7b_char2_families_dyadic`, `thm7b_char2_families_finite` — both doubly-infinite characteristic-2 families `g^(a,b)` and `g_iter^(a,b)` and all dyadic cascades `t ≥ 1`.

### Proposition 10 — Prime-Preserving `α = -1` Interleaving Lift and Positive Interleaving Lift
- `prop_8w_lift` — lifts any periodic continuant witness `g` of `D(4w - 2, R)` to exact girth `8w + 4` in `D(8w - 1, R)` and `D(8w, R)` with entries in `{±1} ∪ {±g_j}`.
- `prop10_positive_interleave_lift` — general positive interleaving lift (`interleavePos`): over every nontrivial commutative ring `R`, lifts any zero-edge circuit of `D(2s, R)` (`s ≥ 1`) to `D(4s + 3, R)`, and in characteristic `2` (`2s = 4w`) also to `D(8w + 4, R)` (independently proving the circuit-level lifts of Xu–Cheng–Tang 2023 *Finite Fields Appl.* Theorem 2(2), Theorem 2(4), and Corollary 1).
- `prop10_three_smooth_lifts` — concrete `3`-smooth lift corollary at `k ∈ {31, 32, 39, 40, 47, 48, 55, 56, 67, 83, 99, 115}` for all integral domains with `2 ≠ 0, 3 ≠ 0` (independently covering `(55, 29), (56, 29), (83, 43)` of Zhang–Cheng–Tang–Xu 2026, Theorem 3).

### Theorem 9 — Conjecture 46 at 11 Dimensions `k ≤ 27`, Lifts Through `115`, `k = 17, 18`, and `k = 28`
- `thm9a_all_q_ge_4`, `thm9a_infinite` — exact conjectured girths `g_k` at all 21 base and lifted dimensions `k ∈ {11, 12, 13, 14, 19, 20, 21, 22, 25, 26, 27, 31, 32, 43, 47, 48, 55, 56, 67, 99, 115}` for every finite field `|F| ≥ 4` and every infinite field.
- `thm9b_k17_k18_except_gcd_30` — exact girth `22` for `D(17, F)` and `D(18, F)` for every finite field `|F| ≥ 4` except possibly `|F| = 3^m` with `gcd(m, 30) = 1`.
- `thm9c_D28_binary`, `thm9c_k28_no_mod3_unit_solution`, `thm9c_k28_ring_obstruction`, `thm9c_k28_int_dvd_three`, `thm9c_variety_exponents` — binary `k = 28` circuit, pure-kernel `(ZMod 3ˣ)^16` exhaustion, ring-homomorphism and integer divisibility `3 ∣ b.prod` obstructions, and the arithmetic of the variable-minus-degree counts (`χ_{28} = -40`; the identification with the circuit variety is by written proof).

### Theorem 11(a) & Conditional Theorem 11(b) — Ternary Girths `D(k, 3)`
- `D3_exact_girths_highlights` — exact ternary girths at newly settled/sharpened dimensions `47, 48 (52)`, `55, 56 (60)`, `79, 80 (84)`, `99 (104)`, alongside independent proofs of earlier literature entries `15, 16 (20)` (DS28 Table 4 / Xu–Cheng–Tang 2023) and `103, 104 (108)` (specialization of Cheng–Chen–Tang 2016, Theorem 1).
- `D3_exact_girths_remaining` — remaining 16 exact ternary girths (`k = 2, 3, 7, 8, 13, 14, 19, 23, 24, 31, 32, 35, 49, 50, 51, 67`, all previously tabulated in Xu–Cheng–Tang 2023 Table 1 via DS28 Table 4, including specializations of Cheng–Chen–Tang 2014 Theorem 2 and 2016 Theorem 1), completing all 27/27 exact ternary girths of Theorem 11(a).
- `D3_upper_bounds_30_34_39_42`, `D3_k52_bounds_56_60` — kernel-checked ternary upper bounds at `k = 30, 34, 39, 42` and `56 ≤ girth D(52, 3) ≤ 60`.
- `R19_4_2_exact_table_from_bfs` (**CONDITIONAL**) — Theorem 11(b): takes the 5 atomic external exhaustive-search lower bounds (`R19_4_2_BFSLowerBounds` at `k = 27, 33, 36, 40, 43`) as explicit hypotheses and derives exact girths for all 19 dimensions in `k ∈ {27..30, 33..34, 36..48}`.

### Proposition 13 — Second Proof of the Binary Girth Law (Cheng, Chen, and Tang 2014, Theorem 3)
Originally proved by X. Cheng, W. Chen, and Y. Tang (*Discrete Math.* **335** (2014), 25–34, Theorem 3, `doi:10.1016/j.disc.2014.07.004`, Zbl 1298.05227) and quoted in M. Xu, X. Cheng, and Y. Tang (*Finite Fields Appl.* **92** (2023), 102296, Example 1). Proved here independently via an affine unipotent 4-step operator `T4(p) = (I + N)p + b` over `ZMod 2`:
- `D2_exact_girth_law`, `D2_exact_girth_orig_law` — `girth D(k, 2) = 2^s` for `s ≥ 3` and `2^(s-1) - 4 < k ≤ 2^s - 4` in both sign models.
- `D2_girth_gt_16_of_ge_13` — refutation of the `2^(k-3) C_16` survey claim (Lazebnik–Sun–Wang 2017; Lazebnik–Wang DS28 2026) for every `k ≥ 13`.

## Verification

```sh
lake build LazebnikUstimenko LazebnikUstimenko.Verify Challenge Solution
lake env lean LazebnikUstimenko/Verify.lean
```

## Disclosure & License

Generated and checked by AI research agents built and directed by **Tyler B. Hughes**. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted. Licensed under Apache-2.0.
