# Quality pass (Tau Ceti filters)

Final pass (December 2026) on the finished formalization, with the criteria of the companion projects
`../MR2277823/blueprint/QUALITY_PASS.md` and `../MR2036925/blueprint/QUALITY_PASS.md`, on branch
`impl/qp`. It started at `16d986b`; `main` was merged during the pass (`09f3edd`), when `Riesz`,
`Perturbation` and `Main` were finished, and they are covered. The frozen `Defs.lean` and the vendored
`JensenUniqueness.lean` and `HilbertLemmas.lean` were not edited.

## Mechanical checks on the final tree

* `scripts/lbuild MarcinkiewiczZygmund`: success, no warning, no `sorry`.
* `scripts/lbuild --file scratch/lint.lean` (`#lint in MarcinkiewiczZygmund`, 14 linters): 318
  declarations plus 376 automatically generated ones; no error.
* `#print axioms` of the 26 theorems of `comparator/config.json`: `propext`, `Classical.choice`,
  `Quot.sound` only.
* `python3 scripts/check_statements.py scaffold-reviewed .`: no statement changed, except the
  approved removal of an unused argument (Q3).
* `python3 scripts/check_binders.py MarcinkiewiczZygmund`: 0 binders to review.
* `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`,
  `maxHeartbeats`, `have _ :=` or `(_h` in `MarcinkiewiczZygmund/`.
* `linter.flexible`, on a copy of every file except `Defs.lean` and the vendored ones: no warning.
  (Each copy ended with a deliberate violation, which was reported.)
* 18 files, 8417 lines. No line longer than 100 characters.
* `scripts/extract_statements.py` and `scripts/make_challenge.py` regenerate
  `comparator/statements.lean`, `MZChallenge.lean` and `comparator/config.json` with no change.
  `MZChallenge` (with its intended `sorry`s) and `MZSolution` build. `lake comparator` was not run.

## Q1–Q6

* **Q1, library duplicates: changed.**
  - Parseval's identity for polynomials is Mathlib's `Polynomial.sum_sq_norm_coeff_eq_circleAverage`
    (`circlePow_two_eval`); it replaces two computations by hand (`exists_localizer`, `Density`).
  - `norm_cos_le` (Transfer) is Tau Ceti's `Complex.norm_cos_le_exp_abs_im`.

  Kept: the complex `csinc` (Mathlib's `sinc` is real), `summable_one_div_one_add_sq`, the submean
  inequality for `C²` functions with `Δ ≥ 0` (Riesz), `eval_derivative_prod_div` (Bernstein).
  Search: by keyword in the sources of Mathlib and Tau Ceti; `exact?` was not run, so a duplicate with
  an unexpected name may remain.
* **Q2, project duplicates: changed.** One public copy, with a docstring:
  - in `Basic`: the roots of unity (`unityRoot` replaces `root` of Classical and `lattice` of Density),
    their spacing (`four_div_le_norm_circleExp_sub`, from Main) and orthogonality; the count of roots in
    an arc (Main; also used by Density); growth of polynomials off the circle (Hardy, Compactness);
    constants and degree `0` in `circlePow` (PlancherelPolya, Localization, Perturbation, Riesz);
    `q(cz)` (Hardy, Localization, PlancherelPolya, Transfer); `circleMap 0 r θ` (Hardy, Bernstein);
    injectivity of a separated generation; the angle of a short chord (Perturbation, PlancherelPolya);
    the dual function `|z|^{p-2}z` (Classical, Riesz);
  - in `Riesz`: the API of `partialSum`; Classical now uses self-adjointness of the partial sum
    operator instead of its own computation;
  - in `Hardy`: the annulus lemmas (PlancherelPolya, `corollary8`);
  - in `Transfer`: one `differentiable_dslope` for the two difference quotients.
* **Q3, hypotheses and imports: changed.**
  - `arcCard_le_of_separated` does not need `[Finite ι]`. `#lint` found it, and the argument was
    removed. It is an auxiliary lemma, and the new statement is stronger.
  - Each `classical`, and each public import of a project or Tau Ceti module, was removed in turn and
    the file elaborated again. Four `classical`s (three in Density, one in Perturbation) and two imports
    of Main (`Approximation`, `Classical`; both are still imported by the root module) were redundant.
    `TauCeti.Analysis.InnerProductSpace.Laplacian.Basic` also reaches Riesz transitively; it stays
    because Riesz uses its lemmas.
* **Q4, proofs: changed.** The declarations of 101–163 lines that were split: `exists_localizer`,
  `theorem5`, `exists_revIneq_of_forall_isUniquenessSet`, `lemma14`, `theorem11_fin`,
  `IsMZWith.norm_le_of_isWeakLimit`, `corollary8` and the two convexity lemmas of Hardy. Four
  declarations have 101–102 lines (`RevIneq.exists_top`, `exists_subseq_weaklyConverges`,
  `convexOn_exp_mul_circlePow`, `exists_revIneq_of_forall_isUniquenessSet`); they were left.
  No proof argument of the paper was replaced by another one. `nlinarith` calls were not reviewed one
  by one.
* **Q5, names and docstrings: changed.** Every declaration of the project files has a docstring, private
  ones included. The module docstrings have "Implementation notes" (not the vendored files and `Defs`).
  Frozen names and docstrings are unchanged.
* **Q6, blueprint: changed.** M01–M15 end with "Implementation notes" that describe the final code. The
  plans above them are the original ones and may name helpers or routes that were not used.

## Changes of declarations

The only declaration of the scaffold that changed is `arcCard_le_of_separated` (Q3). All removed declarations were private.

| Module | Removed (replaced by a shared or library lemma) | New |
|---|---|---|
| Basic | – | public: `circleMap_zero_eq_mul_circleExp`, `circlePow_const`, `circlePow_eval_of_natDegree_eq_zero`, `circlePow_two_eval`, `natDegree_comp_C_mul_X_le`, `norm_eval_le_of_forall_circle`, `eval_eq_eval_reflect_mul_pow`, `norm_eval_reflect_inv`, `norm_eval_le_mul_pow_of_forall_circle`, `continuous_eval_circleExp`, the three lemmas on `\|z\|^{p-2}z`, `exists_eq_mul_circleExp_of_norm_le`, `circleExp_two_pi_mul_div_emod`, `four_div_le_norm_circleExp_sub`, `unityRoot` and seven lemmas, `le_arcCount_rootsFamily`, `IsSeparated.injective_pt`; private: `half_le_norm_sum_exp_pow` |
| Bernstein | `circleMap_one_eq` | – |
| Classical | `root`, `coe_root`, `le_norm_root_sub`, `root_injective`, `sum_root_pow_mul_conj`, `coeff_partialSum`, `natDegree_partialSum_le`, `continuous_norm_rpow_mul` | – |
| Compactness | `norm_eval_le_one_of_norm_le_one`, `norm_eval_le_pow_of_norm_le_one`, `injective_pt` | `tendsto_atTop_of_counterexamples` |
| Density | `lattice`, `orthonormal_lattice`, `exists_lattice_finset` | `orthonormal_kernelVec_unityRoot`, `exists_unityRoot_finset` |
| Hardy | `circleMap_zero_eq`, `eval_eq_eval_reflect`, `norm_eval_eq_norm_eval_reflect`, `eval_comp_C_mul_X`, `natDegree_comp_C_mul_X_le` | public: `isCompact_annulus`, `annulus_ae_eq`; private: `setIntegral_annulus_norm_eval_rpow`, `continuousOn_integral_vertical`, `nonpos_of_forall_exp_mul_le` |
| Localization | `circlePow_eval_of_natDegree_eq_zero` | `exists_forall_norm_eval_le_of_le`, `exists_bound_of_degree_le` |
| Main | `circleExp_two_pi_mul_div_emod`, `four_div_le_norm_circleExp_sub`, `le_arcCount_rootsFamily` (moved to Basic) | – |
| NoMinimal | – | `fejerPart`, `continuous_fejerPart`, `integral_norm_fejerPart_le`, `integral_fejerPart_mul_laurent_inv`, `sum_fejerCoeff_mul_inv` |
| Perturbation | `exists_eq_mul_circleExp_of_norm_le` (moved to Basic), `norm_eval_rpow_eq_of_natDegree_le_zero` | `circlePow_le_of_fibres` |
| PlancherelPolya | `circlePow_const` | – |
| Riesz | `continuous_eval_circleExp`, `circlePow_const` | public: `coeff_partialSum`, `natDegree_partialSum_le`, `partialSum_eval_of_natDegree_le`; now public: `eval_partialSum`, `integral_partialSum_mul_conj_comm` |
| Transfer | `norm_cos_le` | `eventually_norm_regularized_sub_le` |

## Candidates for the library

General lemmas proved or vendored here that could go to a common library. (p) marks private ones.
That they are missing from Mathlib and Tau Ceti was only checked by keyword.

| Name | File | Statement |
|---|---|---|
| `circlePow_two_eval` | Basic | `∫₀^{2π}\|q(e^{iθ})\|² = 2π ∑_{k<N}\|q_k\|²` for `deg q < N` |
| `norm_eval_le_mul_pow_of_forall_circle` | Basic | `\|q\| ≤ M` on the circle and `deg q ≤ n` give `\|q(z)\| ≤ M\|z\|ⁿ` for `\|z\| ≥ 1` |
| `four_div_le_norm_circleExp_sub` | Basic | two different `N`-th roots of unity are at distance at least `4/N` |
| `sum_unityRoot_pow_mul_conj` | Basic | orthogonality of the characters of the `(K+1)`-th roots of unity |
| `exists_localizer` | Basic | a polynomial of degree `≤ K`, `\|a\| ≤ 1`, `a(1) = 1`, `\|a\| ≥ 1/4` for `\|θ\| ≤ 1/K`, `∫\|a\|^p ≤ 4π/(K+1)` |
| `mahlerMeasure_derivative_le` | Bernstein | `M(q') ≤ n M(q)` |
| `theorem4`, `theorem4_sup` | Bernstein | Bernstein's inequality in `L^p(𝕋)`, `0 < p ≤ ∞`, constant `n` |
| `lintegral_rpow_mul_posLog` (p) | Bernstein | `u^p = p² ∫₀^∞ a^{p-1} log⁺(u/a) da` |
| `lemma6_monotoneOn`, `lemma6_logConvex` | Hardy | Hardy's convexity theorem |
| `convexOn_of_le_average` (p) | Hardy | a continuous function with the sub-mean-value inequality in one direction is convex |
| `exists_circlePow_partialSum_le` | Riesz | M. Riesz's theorem for the analytic partial sums |
| `circlePow_le_circlePow_re` | Riesz | `‖F‖_p^p ≤ 2/(p-1) ‖Re F‖_p^p`, `1 < p ≤ 2`, `Im F(0) = 0` |
| `le_circleAverage_of_laplacian_nonneg` (p) | Riesz | `u ∈ C²` with `Δu ≥ 0` is at most its circle average |
| `exists_dualFrame` (p) | Density | a finite frame has a dual frame with the reciprocal bound |
| `sum_inv_sq_le` (p) | Density | `∑ θ⁻² ≤ 2(ρ⁻² + (ρδ)⁻¹)` for `δ`-separated `θ` with `\|θ\| ≥ ρ` |
| `exists_subseq_weaklyConverges` | WeakLimits | weak (Hausdorff on compacta) compactness of sequences of subsets of `ℝ` |
| `MemBernstein.exists_polynomial` | Transfer | periodization of a function of exponential type `π` with decay `x⁻²` |
| `annulus_ae_eq`, `isCompact_annulus` | Hardy | the boundary of an annulus is null; the closed annulus is compact |
| `card_mul_le_of_forall_orthogonal` | HilbertLemmas (vendored) | comparison of dimensions |
| `eq_zero_of_forall_perturbed_lattice` | JensenUniqueness (vendored) | a uniqueness theorem for perturbed lattices |
