# M07 — `Riesz.lean` (M. Riesz's theorem)
Depends on: M01. Not in Mathlib. Tau Ceti has the periodic Hilbert transform (`Analysis.Fourier.RieszTransform.Hilbert.Periodic`, not compiled in the store), but its `L^p` bound is always a hypothesis there.

## 1. `circlePow_le_circlePow_re`, `1<p≤2`
Let `c=(p-1)/2`, `ε>0` and `G(w)=((Re w)²+ε)^{p/2} - c(|w|²+ε)^{p/2}`, a smooth function on `ℂ=ℝ²`. **`ΔG ≥ 0`**: with `x=Re w`, `ρ=|w|`,
`Δ(x²+ε)^{p/2} = p(x²+ε)^{p/2-2}((p-1)x²+ε) ≥ p(p-1)(x²+ε)^{p/2-1}`;
`Δ(ρ²+ε)^{p/2} = p(ρ²+ε)^{p/2-2}(pρ²+2ε) ≤ 2p(ρ²+ε)^{p/2-1}`;
and `(ρ²+ε)^{p/2-1} ≤ (x²+ε)^{p/2-1}` as `p/2-1 ≤ 0`, `x² ≤ ρ²`. So `ΔG ≥ p(p-1)(x²+ε)^{p/2-1} - 2pc(…)=0`.
The three lemmas for the rest are already proved in `Riesz.lean` (private): (i) `laplacian_add_const_rpow` with `s=p/2` and `q(w)=(Re w)²` (`|∇q|²=4x²`, `Δq=2`) or `q(w)=|w|²` (`|∇q|²=4ρ²`, `Δq=4`, `TauCeti.laplacian_norm_sq`) gives the two formulas and `ΔG ≥ 0`; (ii) `laplacian_comp_eval_nonneg`: `Δ(G∘F)=|F'|²ΔG(F) ≥ 0`; (iii) `le_circleAverage_of_laplacian_nonneg` for `u=G∘F`: `G(F(0)) ≤ avg_{|z|=1}G(F)`.
With `F(0)=u₀` real: `G(F(0)) = (1-c)(u₀²+ε)^{p/2} ≥ 0`. So `c∫(|F|²+ε)^{p/2} ≤ ∫((Re F)²+ε)^{p/2}`; let `ε→0` (dominated convergence, or uniform convergence of continuous functions): `c∫|F|^p ≤ ∫|Re F|^p`.

## 2. Positive frequencies, `1<p≤2`
For a real trigonometric polynomial `u=∑_{|k|≤N}c_kz^k`, `c_{-k}=\bar c_k`, let `F=c_0+2∑_{k≥1}c_kz^k`; `Re F=u` on the circle, `F(0)=c_0` real. So `P₊u:=∑_{k≥0}c_kz^k=(F+c_0)/2` and `‖P₊u‖_p ≤ C‖u‖_p` (`|c_0|^p ≤ avg|u|^p` by Jensen). For complex `u` write `u=u₁+iu₂`, `u₁,u₂` real trigonometric polynomials with `|u_i| ≤ |u|` (`u₁` has the coefficients `(c_k+\bar c_{-k})/2`). Then `∑_{k=0}^nc_kz^k = P₊u - z^{n+1}P₊(z^{-n-1}u)` (this uses the bound for complex `u`). So `S_n` is bounded, uniformly in `n` and `N`, on trigonometric polynomials.
**Continuous `g`**: let `u_j→g` uniformly, `u_j` trigonometric polynomials (`exists_isTrigPoly_norm_sub_le`, M01). The coefficients converge, so `S_nu_j→S_ng` uniformly (`n` fixed), and the inequality passes to the limit.

## 3. `p>2`
Let `p'=p/(p-1)∈(1,2)`, `g` continuous, `v=S_ng` (polynomial), `h=|v|^{p-2}v`, continuous. `∫|v|^p = ∫v\bar h = ∫(S_ng)\bar h = ∫g\overline{S_nh}` (both are `2π∑_{k=0}^nĝ(k)\overline{ĥ(k)}`) `≤ ‖g‖_p‖S_nh‖_{p'} ≤ C‖g‖_p‖h‖_{p'} = C‖g‖_p‖v‖_p^{p-1}`. If `‖v‖_p≠0`, divide. (Hölder: `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` / `intervalIntegral` version.)

## Implementation notes
* Step 2 does not split into real and imaginary trigonometric polynomials as written: `u = z^{-N}Q`, its analytic part is `Q /ₘ X^N`, expressed through two polynomials whose real parts are `Re u` and `-Im u` (`exists_re_eq`), and `S_n u` is a difference of two such parts (`partialSum_eq_sub`).
* The limit `ε → 0` in step 1 uses the subadditivity of `t ↦ t^{p/2}`.
* Public for M08: `eval_partialSum`, `coeff_partialSum`, `natDegree_partialSum_le`, `partialSum_eval_of_natDegree_le`, `integral_partialSum_mul_conj_comm`.
