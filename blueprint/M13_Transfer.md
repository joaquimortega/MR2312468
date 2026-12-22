# M13 — `Transfer.lean` (first half of Theorem 19)
Depends on: M12. Tau Ceti: `PhragmenLindelof.norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp`, `Differentiable.exists_eq_polynomial_eval_of_frequently_norm_le_rpow`. Mathlib: `Function.Periodic.cuspFunction`.

The paper says "with the same arguments as in [1]". Beurling's argument goes through the stability of sampling sets. The proof here is short and self-contained.

## `MemBernstein.norm_le`, `memBernstein_of_norm_le`
Phragmén–Lindelöf (Tau Ceti lemma with `a=π`). Conversely `|Im z| ≤ |z|`, `|f(x)| ≤ M` on `ℝ` (`M ≥ 0`).

## `MemBernstein.exists_polynomial` (periodization)
`h` of type `π`, `(1+x²)|h(x)| ≤ A`. The functions `h` and `w²h(w)` are of the Bernstein class, so `(1+|w|²)|h(w)| ≤ 2Ae^{π|Im w|}`. Let `G(w)=e^{iπw}h(w)`, `G_n(w)=∑_{k∈ℤ}G(w+nk)`.
* `|G(w+nk)| ≤ e^{-π Im w}·2Ae^{π|Im w|}/(1+|w+nk|²)`, so the series converges locally uniformly, `G_n` is entire (`differentiableOn_tsum_of_summable_norm` on bounded open sets) and `n`-periodic, and `|G_n(w)| ≤ C_n e^{π|Im w|-π Im w}`, where `C_n=2A sup_x∑_k1/(1+(x+nk)²) < ∞`.
* `Φ=cuspFunction n G_n`, `G_n(w)=Φ(e^{2πiw/n})`. `Φ` is holomorphic off `0`, and at `0` because `G_n` is bounded for `Im w → ∞` (`differentiableAt_cuspFunction_zero`). For `|ζ|=ρ≥1`, `ζ=e^{2πiw/n}`, `Im w=-n log ρ/2π`, so `|Φ(ζ)| ≤ C_ne^{2π|Im w|}=C_nρ^n`. By Liouville's theorem `Φ` is a polynomial `q` of degree `≤n`.
* For `|x| ≤ n/2`: `|q(e^{2πix/n})-e^{iπx}h(x)| ≤ ∑_{k≠0}|h(x+nk)| ≤ ∑_{k≠0}A/(n²(|k|-1/2)²) = C/n²`.

## `IsMZWith.norm_le_of_isWeakLimit`
Let `φ`, `τ` be the data of the weak limit, `S_k=Λ(φ(k))-τ_k`.
**(1) First for `h` with `(1+x²)|h(x)| ≤ A`.** Let `n=φ(k)` (`→∞`), `q=q_n` the polynomial above, and `q̃(z)=q(e(-2πτ_k/n)z)`, of degree `≤n`. MZ in the generation `n` for `q̃`: for `|x|≤n/2`,
`|q(e(2πx/n))| ≤ C max_j|q̃(z_{n,j})|`. Each `z_{n,j}e(-2πτ_k/n)=e(2πt/n)` with `|t|≤n/2`, and `t+τ_k∈Λ(n)`, so `t∈S_k`. `|q(e(2πt/n))| ≤ |h(t)|+C'/n²`. **Claim**: for every `η>0`, for `k` large, `|h(t)| ≤ s+η` for all `t∈S_k`. If `|t|≥A₁`, `|h(t)| ≤ A/(1+A₁²) ≤ η`. If `|t|≤A₁`, there is `y∈Λ` with `|t-y|<ε`, and `|h(t)| ≤ |h(y)|+η` by uniform continuity of `h` on `[-A₁-1,A₁+1]`. So `|h(x)| ≤ C'/n²+C(s+η+C'/n²)`; `k→∞`, `η→0`.
**(2) In general**, `(1+|x|)|h(x)| ≤ A`. For `0<η<1` let `h_η(w)=h((1-η)w)σ(ηw)`, `σ(w)=(sin(πw/2)/(πw/2))²`, `σ(0)=1`: entire, `|σ(w)| ≤ e^{π|Im w|}` (type `π`, bounded by `1` on `ℝ`), `|σ(x)| ≤ C/(1+x²)`. `h_η` is entire of type `(1-η)π+ηπ=π` and decays like `1/x²` (constants depending on `η`). `sup_ℝ|h_η-h| → 0` as `η→0`: for `|x|` large both are small, uniformly in `η≤1/2`; on compact sets, uniform convergence. Apply (1) to `h_η` with `s_η=s+sup|h_η-h|`.
`sin(w)/w`: use `dslope`, or  `∫₀^1cos(uw)du`, which gives at once that it is entire and the bounds.

## `IsMZ.isUniquenessSet_of_isWeakLimit`
**Λ is relatively dense**: there is `ρ₀` such that every interval `[x₀-ρ₀,x₀+ρ₀]` meets `Λ`. Take `h(w)=σ(w-x₀)`, `h(x₀)=1`: `1 ≤ C sup_Λ|h| ≤ CC'/(1+ρ₀²)` if `Λ` misses the interval. So `∑_{λ∈Λ}1/|x-λ| = ∞`: for finite subsets the sum is arbitrarily large (choose `λ_i∈Λ∩[4iρ₀,4iρ₀+2ρ₀]`, `i≥0`; these intervals are disjoint, so the `λ_i` are different, and `|x-λ_i| ≤ |x|+(4i+2)ρ₀`; harmonic series).
**Conclusion.** Let `f` be of the Bernstein class, `f=0` on `Λ`, `|f|≤M` on `ℝ`. `|f'(λ)| ≤ Me^π` for real `λ` (Cauchy's estimate on `|z-λ|=1`). Let `x∈ℝ∖Λ` and `F⊂Λ` finite. `h(w)=∑_{λ∈F}c_λf(w)/(w-λ)`, `c_λ=sgn(x-λ)`, with the removable singularities filled (`dslope f λ`). `h` is entire, of type `π` (`‖dslope f λ w‖ ≤ Me^π e^{π|Im w|}` for all `w`: if `|w-λ|≥1` it is at most `|f(w)|`; if `|w-λ|<1`, the maximum principle on the disc, `Complex.norm_le_of_forall_mem_frontier_norm_le`; then `memBernstein_of_norm_le`), and `(1+|x|)|h(x)|` is bounded. On `Λ`: `h(μ)=c_μf'(μ)` for `μ∈F` and `h(μ)=0` for `μ∈Λ∖F`. So `|h| ≤ Me^π` on `Λ` and `|f(x)|∑_{λ∈F}1/|x-λ| = |h(x)| ≤ CMe^π`. As `F` is arbitrary, `f(x)=0`. So `f=0` on `ℝ`, and `f=0`.

## Implementation notes
* The uniform convergence of the regularizations `h((1-η)t)·fejer(ηt)` is `eventually_norm_regularized_sub_le`.
* The difference quotients are `dslope` (`differentiable_dslope`), and `sin w / w` is `dslope sin 0`.
