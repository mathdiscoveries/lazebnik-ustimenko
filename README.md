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

## Prior Work and Antecedents

- **Felix Lazebnik and Vasyl Ustimenko**, *"Explicit construction of graphs with an arbitrary large girth and of large size"* (`https://doi.org/10.1016/0166-218X(94)00058-L`) — Introduces the graphs D(k, q) and proves the classical girth lower bound girth D(k, q) >= g_k (k + 5 for odd k, k + 4 for even k). Independently proved over every integral domain in LazebnikUstimenko/LowerBound.lean via the division-free A(n, R) covering...
- **Vladislav Taranchuk**, *"A simple proof for the lower bound of the girth of graphs D(n, q)"* (`https://doi.org/10.1016/j.disc.2023.113705`) — Gives the simplified proof of the Lazebnik-Ustimenko girth lower bound via Ustimenko's auxiliary graph A(n, q) and the covering map D(2k + 1, q) -> A(k + 2, q) (full preprint read in full). LazebnikUstimenko/LowerBound.lean directly adapts this argument...
- **Xiaoyan Cheng, Wenbing Chen, and Yuansheng Tang**, *"On the girth of the bipartite graph D(k, q)"* (`https://doi.org/10.1016/j.disc.2014.07.004`) — Full published 10-page journal text read in full. Section 2 (p. 26) defines the isomorphic graph Lambda_{k,q} ~= D(k, q); Theorem 1 (p. 31) gives closed-form path coordinates via continuant-type sums rho_s, and Corollary 1 (p. 32) re-proves the lower bound...
- **Xiaoyan Cheng, Wenbing Chen, and Yuansheng Tang**, *"On the conjecture for the girth of the bipartite graph D(k, q)"* (`https://doi.org/10.1016/j.disc.2016.03.018`) — Full published 9-page journal text read in full. Theorem 1 (p. 2391, eq. (34)) is the paper's sole theorem: for any prime p and positive integers h, m, s with h | (p^m - 1) and h p^s > 3, g(Lambda_{2 h p^s - 4, p^m}) = g(Lambda_{2 h p^s - 5, p^m}) = 2 h...
- **Ming Xu, Xiaoyan Cheng, and Yuansheng Tang**, *"Girth of the algebraic bipartite graph D(k, q)"* (`https://doi.org/10.1016/j.ffa.2023.102296`) — Author preprint arXiv:2209.01896v1 read in full (published journal Table 1 [to check]). Theorem 1 (girth D(4t + 2, q) = girth D(4t + 1, q)) is independently proved over every integral domain in half_turn_law_and_rescale and combined with Pikuta (2008)...
- **Zoltan Furedi, Felix Lazebnik, Akos Seress, Vasyl Ustimenko, and Andrew J. Woldar**, *"Graphs of Prescribed Girth and Bi-Degree"* (`https://doi.org/10.1006/jctb.1995.1033`) — Full text consulted. Theorem C proves girth D(2h - 5, q) = 2h whenever h | (q - 1), covering in particular D(9, q) = 14 for all q == 1 (mod 7) (independently covered by D9_D10_exact_girth_14_all_q_ge_4), odd-index divisibility specializations inside...
- **Piotr Pikuta**, *"Exact values of girth for some graphs D(k, q) and upper bounds of the order of cages"* (`https://admjournal.luguniv.edu.ua/index.php/adm/article/view/810`) — Full text consulted. Proves girth D(9, q) = 14 (and k = 5, 7, 11) over finite fields of characteristic greater than 3, leaving characteristics 2 and 3 open. That case is contained in D9_D10_exact_girth_14_all_q_ge_4 and thm9a_all_q_ge_4, proved here...
- **Chen Zhang, Xiaoyan Cheng, Yuansheng Tang, and Ming Xu**, *"On the algebraic bipartite graphs D(4s, q)"* (`https://arxiv.org/abs/2611.16470`) — Full 20-page preprint arXiv:2611.16470v1 read verbatim. Section 2 (Lemmas 1, 3, 4, 5, 7) and Theorem 1(3) (the step-grid criterion) are used in the companion paper's written proof of Theorem 7(a) and independently proved over every integral domain in...
- **Felix Lazebnik, Vasiliy A. Ustimenko, and Andrew J. Woldar**, *"A new series of dense graphs of high girth"* (`https://doi.org/10.1090/S0273-0979-1995-00569-0`) — Studies the connected components CD(k, q) of D(k, q), states the difference-coordinate equations, and summarizes the girth lower bound of Lazebnik-Ustimenko (1995) and exact-girth results of Furedi et al. (1995).
- **Ming Xu, Xiaoyan Cheng, and Yuansheng Tang**, *"On the girth cycles of the bipartite graph D(k, q)"* (`https://doi.org/10.1016/j.disc.2023.113500`) — Full author preprint arXiv:2207.12752 read (Sections 2-5, Theorems 2 and 3). Determines all girth cycles of D(k, q) for 3 <= k <= 5, q > 3 (and 3 <= k <= 8, q = 3). With the dimension-pair theorem of Xu, Cheng, and Tang (2023, Finite Fields Appl., Theorem...
- **Felix Lazebnik, Shuying Sun, and Ye Wang**, *"Some families of graphs, hypergraphs and digraphs defined by systems of equations: a survey"* (`https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/3/7714/files/2022/03/Lazebnik_Sun_Wang_12_2016.pdf`) — Section 6.1, Proposition 2 (with proof; restated as Proposition 38 of Lazebnik-Wang DS28, which attributes it to Sun 2017 and to this survey) shows that coordinate rescalings give isomorphic graphs; its a_i = +-1 specialization is the isomorphism between...
- **Shuying Sun**, *"On some families of algebraically defined graphs"* (Sun 2017, Ph.D. thesis, University of Delaware (DS28 ref. [146])) — Original dissertation unavailable [to check]; overlap established from the statements of DS28 Theorems 50 and 55 (attributed there to Sun). Theorem 55 (characteristic-p propagation girth D(p g_k - 5, q) = girth D(p g_k - 4, q) = p g_k from girth D(k, q) =...
- **Felix Lazebnik and Ye Wang**, *"Some families of graphs, hypergraphs and digraphs defined by triangular systems of polynomial equations"* (`https://doi.org/10.37236/14054`) — States Conjecture 46, Problem 47, Tables 4 and 7 (including the four empty Table 7 cells, closed by Theorem 5(b) of the companion paper), and repeats the k >= 5 binary C_16 claim refuted for k >= 13 by D2_girth_gt_16_of_ge_13.
