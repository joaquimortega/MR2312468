# M01 — `Basic.lean`
Depends on: `Defs`. Used by all.

## Integrals over the circle
* `circlePow_nonneg`: integral of a nonnegative function, `0 ≤ 2π`.
* `circlePow_mul_left`: `w = e(s)`; `f(e(s)e(θ)) = f(e(s+θ))`. The integrand `θ ↦ ‖f(e(θ))‖^p` is `2π`-periodic, for any `f`; use `intervalIntegral.integral_comp_add_left` and `Function.Periodic.intervalIntegral_add_eq` (no integrability is needed).
* `circlePow_mul_inv`: `u e(θ)⁻¹ = e(s-θ)`; `intervalIntegral.integral_comp_sub_left` and periodicity.
* `intervalIntegrable_norm_eval_rpow`: continuous (`Continuous.rpow_const` with exponent `≥ 0`).
* `circlePow_eval_pos`: the integrand is continuous and `≥ 0`, and nonzero somewhere (a nonzero polynomial has finitely many roots, the circle is infinite). `intervalIntegral.intervalIntegral_pos_of_pos_on` needs positivity everywhere; use `intervalIntegral.integral_pos` (continuous, nonneg, one point where positive).

## Arcs and chords
* `norm_circleExp_sub_le`: `|e^{is}-e^{it}| = 2|sin((s-t)/2)| ≤ |s-t|` (`Real.norm_exp_I_mul_ofReal_sub_one_le`; the exact chord formula is `Complex.norm_exp_I_mul_ofReal_sub_one`; after factoring `e^{it}`).
* `abs_le_norm_circleExp_sub_one`: `|e^{it}-1| = 2|sin(t/2)| ≥ (2/π)|t|` for `|t| ≤ π` (`Real.mul_le_sin`).
* `exists_eq_mul_circleExp`: `t = arg(z/w)`, `Circle.exp_arg`.

## Points in an arc
* `arcCount_eq_arcCard`: `rfl`.
* `arcCard_mono`: inclusion of subtypes (`Nat.card_le_card_of_injective`, finite).
* `arcCard_add_two_pi`: the two predicates are equivalent, `t ↦ t+2π`.
* `arcCard_le_mul`: if `L ≤ 0` the left side is `0` and `A ≥ 0` (if `ι` is empty all is `0`; `A ≥ arcCard ≥ 0` for some `x`). Otherwise `N ≥ 1`, `L' > 0`. Put `η = (NL'-L)/N > 0`, and take the arcs `(x + i(L'-η) - η/2, …+L')`, `i=0,…,N-1`: consecutive ones overlap, they cover `(x, x+L)`, since `N(L'-η) = L` and the arc `i` contains `[x+i(L'-η), x+(i+1)(L'-η)]`. For `t ∈ (x,x+L)` take `i = ⌊(t-x)/(L'-η)⌋ ≤ N-1`. (`L'-η = L/N > 0`.) Then count: the set for `L` is in the union of `N` sets, `Set.ncard_iUnion_le` or `Finset.card_biUnion_le`.
* `arcCard_le_of_separated`: choose for every `j` in the subtype its `t_j ∈ (x,x+L)`. For `j≠k`, `δ ≤ |z_j-z_k| ≤ |t_j-t_k|`. Then `j ↦ ⌊(t_j-x)/δ⌋` is injective into `{0,…,⌊L/δ⌋}`, so there are at most `⌊L/δ⌋+1` points.
* `card_le_of_separated`: every `z ≠ 1` of the circle is in the arc `(0,2π)`; at most one `j` has `z_j=1` (points are different as `δ>0`). So `card ≤ arcCard z 0 (2π) + 1`.
* `IsSeparated.exists_card_le`: for `n ≥ 1`, `δ=ε/n`: `m_n+1 ≤ 2πn/ε+2 ≤ (2π/ε+2)(n+1)`; for `n=0` take the maximum with `m_0+1`.
* `IsSeparated.exists_arcCount_le`: `L=1/n`, `δ=ε/n`: at most `1/ε+1`.

## Three shared facts
* `integral_circleExp_zpow`: `z^k=e^{ikθ}`, antiderivative `e^{ikθ}/(ik)` for `k≠0`. Used in M01, M06, M07, M08.
* `exists_isTrigPoly_norm_sub_le`: `AddCircle.span_fourier_closure_eq_top` (dense span in `C(AddCircle (2π),ℂ)`; transfer with `AddCircle.homeomorphCircle'`), or Stone–Weierstrass on `Circle`. A linear combination of finitely many `z^k` is `IsTrigPoly N` for `N` large. Used in M07, M09.
* `exists_ne_zero_natDegree_le_of_card_le`: `∏_j(X-z_j)`. Used in `IsMZ.le_m` and in M05.

## One generation
* `exists_forall_norm_eval_le_of_injective`. Lagrange interpolation: for `deg q ≤ n ≤ M`, `q = ∑_j q(z_j) ℓ_j` with `ℓ_j` the Lagrange basis of the `M+1` different nodes (`Lagrange.sum_basis`/`Lagrange.eq_interpolate`, degree `< card`). So `|q(w)| ≤ (∑_j sup_𝕋|ℓ_j|) max_j|q(z_j)|`. Add `1` to the constant to make it positive. `Finite.le_ciSup`/`le_ciSup (Set.finite_range _).bddAbove` for the maximum.
* `IsMZ.le_m`: if `m_n < n`, take `q=∏_j(X-z_{n,j})`, monic of degree `m_n+1 ≤ n`, zero at all points. The second inequality gives `circlePow = 0` (`0^p = 0`, `p.toReal>0`), against `circlePow_eval_pos`; for `p=∞` it gives `q=0` on the circle, impossible since `q≠0` has finitely many roots.
* `IsMZ.injective_of_m_eq`: if two points agree, the product over the *image* finset has degree `≤ n` and vanishes at all points; the same contradiction. (Prove first a common private lemma: under `IsMZ`, a polynomial of degree `≤ n` that vanishes at all `z_{n,j}` is `0`.)
* `isMZ_iff_isMZPrinted`: for `n ≥ 1`, `m_n ≤ m_n+1 ≤ 2m_n`, so the constants change by a factor `2`. `m_n≥1` for `n≥1`: under `IsMZ` by the common private lemma (state it for `p≠0`, so that it covers `p<1`) applied to `X-z_{n,0}`; under `IsMZPrinted`, `m_n=0` gives `C/0=0`, against `circlePow_eval_pos` for `q=1`. For `n=0`, `q=c`: `discretePow = |c|^p`, `circlePow = 2π|c|^p`, so any `C ≥ 2π` works in both inequalities. `(ENNReal.ofReal p).toReal = p`, `ENNReal.ofReal p ≠ ∞`.

## The auxiliary polynomial `exists_localizer`
Let `k=⌊K/2⌋`, `D = ∑_{j=0}^k X^j`, `a = ((k+1)⁻¹ D)²`. Degree `2k ≤ K`; `a(1)=1`; `|a| ≤ 1` on the circle. For `|θ|K ≤ 1`: `|(k+1)⁻¹D(e^{iθ}) - 1| ≤ max_j|e^{ijθ}-1| ≤ k|θ| ≤ 1/2`, so `|a| ≥ 1/4`.
For `p ≥ 1`, `|a|^p ≤ |a|` and `∫|a| = (k+1)^{-2}∫|D|² = (k+1)^{-2}·2π(k+1) = 2π/(k+1) ≤ 4π/(K+1)`, since `2(k+1) ≥ K+1`.
`∫₀^{2π}|D|² = 2π(k+1)`: expand `|D|² = ∑_{j,l} e^{i(j-l)θ}` and `∫₀^{2π}e^{imθ}dθ = 2π·[m=0]` (`integral_circleExp_zpow`).

## Implementation notes
* Besides the facts above, `Basic.lean` holds the lemmas used by several modules: `circlePow_const`, `circlePow_eval_of_natDegree_eq_zero`, Parseval (`circlePow_two_eval`, from Mathlib's `Polynomial.sum_sq_norm_coeff_eq_circleAverage`), growth of polynomials off the circle (`norm_eval_le_of_forall_circle`, `eval_eq_eval_reflect_mul_pow`, `norm_eval_le_mul_pow_of_forall_circle`), the dual function `|z|^{p-2}z`, the roots of unity (`unityRoot`, `four_div_le_norm_circleExp_sub`, `sum_unityRoot_pow_mul_conj`, `le_arcCount_rootsFamily`) and `IsSeparated.injective_pt`.
* `exists_localizer`: the lower bound on the arc is the private lemma `half_le_norm_sum_exp_pow`; `∫|D|²` comes from Parseval.
