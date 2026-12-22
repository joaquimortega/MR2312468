# M03 — `Hardy.lean` (Lemmas 6, 7, Corollary 8)
Depends on: M01. Tau Ceti: `AnalyticOnNhd.norm_rpow_le_circleAverage` (submean property of `|g|^p`, `p ≥ 0`), `TauCeti.MeasureTheory.Integral.PolarCoord`.

## 1. Convexity
Fix `p>0`, `f` holomorphic in `|z|<R`, `I(r)=circlePow p (f(r·))`. For real `a` put `s ↦ H_a(s) = e^{as}I(e^s)`, `s<log R`.
**Claim: `H_a` is convex on `(-∞, log R)`.** Let `g(w)=e^{aw/p}f(e^w)`, holomorphic for `Re w<log R`, and `U=|g|^p = e^{a Re w}|f(e^w)|^p`, which is continuous and `2πi`-periodic. `H_a(s) = ∫₀^{2π}U(s+iy)dy`. For `s<log R` and `0<ρ<log R - s`, the submean property at `s+iy` and integration in `y` (Fubini for a continuous function on a compact rectangle; periodicity removes the shift `ρ sin φ`) give
`H_a(s) ≤ (2π)⁻¹∫₀^{2π}H_a(s+ρcos φ)dφ`. (∗)
**Lemma (private)**: a continuous `H` on an open interval `J` with (∗) for all small `ρ` (depending on `s`) is convex. Proof: let `c<d` in `J`, `ℓ` the affine function with `ℓ=H` at `c,d`, `k=H-ℓ`; `k` also satisfies (∗) since `avg cos φ=0`. If `max_{[c,d]}k=M>0`, let `s₀` be the smallest point of the maximum (compactness), `c<s₀<d`. For small `ρ`, `k(s₀+ρcos φ) ≤ M` always and `<M` when `cos φ<0`; the average of a continuous function `≤ M` that is `<M` somewhere is `<M`. Contradiction.

## 2. `lemma6_monotoneOn`
Take `a=0`: `H₀` is convex on `(-∞,log R)` and bounded as `s→-∞` (continuity of `f` at `0`), so it is nondecreasing: if `H₀(s)>H₀(t)`, `s<t`, convexity gives `H₀(u) ≥ H₀(s)+(s-u)(H₀(s)-H₀(t))/(t-s) → ∞` as `u→-∞`. For `r=0`: `I(0)=2π|f(0)|^p ≤ I(r)` is the submean property (or continuity).

## 3. `lemma6_logConvex`
`s_i=log r_i`, `s=(1-t)s₀+ts₁`, `r=e^s=r₀^{1-t}r₁^t`. For every `a`: `e^{as}I(r) ≤ (1-t)e^{as₀}I(r₀)+te^{as₁}I(r₁)`.
`t∈{0,1}`: equality (`x^0=1` also for `x=0`). `r₀=r₁`: trivial, `I^{1-t}I^t=I` (for `I=0`, `0<t<1` both sides are `0`). Otherwise, if `I(r₀),I(r₁)>0`, choose `a` with `e^{as₀}I(r₀)=e^{as₁}I(r₁)=K`. Then `I(r) ≤ Ke^{-as} = (Ke^{-as₀})^{1-t}(Ke^{-as₁})^t`. If one of them is `0`, then `f=0` on that circle (continuity), so `f=0` in the disc and all is `0`; or let `a→±∞`.

## 4. `circlePow_dilate_le`
Let `q* = ∑ \bar c_jX^{n-j}` where `q=∑c_jX^j` (`Polynomial.reflect n` and conjugated coefficients). `|q*(z)|=|z|^n|q(1/z̄)|` for `z≠0`. With `ρ=1/r≤1`, `|q(re^{iθ})| = r^n|q*(ρe^{iθ})|`. Monotonicity for `q*` between `ρ` and `1` gives `∫|q(re^{iθ})|^p ≤ r^{np}∫|q*(e^{iθ})|^p = r^{np}∫|q|^p`.
(Conjugation can be avoided: `|q(re^{iθ})| = r^n|(\text{reflect}_n q)(ρe^{-iθ})|` and `circlePow` is invariant under `θ→-θ`, by `circlePow_mul_inv`.)

## 5. `lemma7`
`r ≥ 1`: left from monotonicity and `e^{-p}≤1`; right from step 4, `r^n ≤ (1+1/n)^n ≤ e`. `r<1`: right from monotonicity; left: `q̃=q(r·)` has degree `≤n` and `q=q̃(r⁻¹·)`, `r⁻¹ ≤ (n+1)/n`, so `‖q‖^p ≤ e^p‖q̃‖^p`.
`lemma7_sup`: the same with the maximum principle: `sup_𝕋|q(r·)| ≤ sup_𝕋|q|` for `r≤1` (`Complex.norm_le_of_forall_mem_frontier_norm_le`), and the reflection. Suprema over the compact `Circle` of continuous functions (`BddAbove` by compactness).

## 6. `corollary8`
Polar coordinates: `∫_{C_n}|q|^p dm = ∫_{1-1/n}^{1+1/n} r I(r)dr` (`TauCeti.integral_annulus_eq_integral_circleMap` for the closed annulus, a.e. equal; from `-π..π` to `0..2π` by periodicity). Upper bound: for `r ≤ 1+1/n`, `I(r) ≤ e^pI(1)` (monotone below `1`, Lemma 7 above), `r ≤ 2`, length `2/n`: `n∫ ≤ 4e^pI(1)`. Lower: on `[1,1+1/n]`, `rI(r) ≥ I(1)`: `n∫ ≥ I(1)`. `C=4e^p`.
For `n=1` the annulus is `0<|z|<2`, and Lemma 7 is not needed for the small radii.

## Implementation notes
* Convexity is proved for the weighted means `s ↦ e^{as}∫|f(e^se^{iθ})|^p`; their continuity is `continuousOn_integral_vertical`. `nonpos_of_forall_exp_mul_le` treats the vanishing means in `lemma6_logConvex`.
* Radii `≥ 1` are treated with `Polynomial.reflect`; for `p=∞` with `norm_eval_le_mul_pow_of_forall_circle` (M01).
* `corollary8` integrates in polar coordinates (Tau Ceti's `integral_annulus_eq_integral_circleMap`); `annulus_ae_eq` and `isCompact_annulus` are shared with M04.
