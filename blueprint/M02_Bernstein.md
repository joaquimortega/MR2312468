# M02 — `Bernstein.lean` (Theorem 4)
Depends on: M01. Mathlib: `Polynomial.mahlerMeasure`, Gauss–Lucas (`Mathlib.Analysis.Complex.Polynomial.GaussLucas`). Tau Ceti: `TauCeti.circleAverage_log_norm_sub_const_eq_log_max` (import `TauCeti.Analysis.SpecialFunctions.Integrals.PosLog`).

The paper quotes Zygmund. His Theorem 3.16 is for `p ≥ 1`; for `0<p<1` with constant `n` the result is due to Arestov (NOTEBOOK). The proof below covers all `p`.

## 1. `mahlerMeasure_derivative_le`
Let `d = natDegree q`; we show `M(q') ≤ d·M(q)`; `d ≤ n`. If `d=0`, `q'=0`, `M(0)=0`. Let `q = a∏(X-α_j)` (`IsAlgClosed.splits`).
Define `R = a ∏_{|α_j|≤1}(X-α_j) ∏_{|α_j|>1}(1-ᾱ_jX)`, of degree `d`, with leading coefficient of modulus `|a|∏_{|α_j|>1}|α_j| = |a|∏max(1,|α_j|) = M(q)` (`mahlerMeasure_eq_leadingCoeff_mul_prod_roots`). All the roots of `R` are in the closed disc.
**Claim**: `|q'| ≤ |R'|` on the circle. Since `|z-α|=|1-ᾱz|` for `|z|=1`, `|q|=|R|` there. For `|z|=1` that is not a root, `zq'/q = ∑w_j`, `w_j = z/(z-α_j) = x_j+iy_j`, and for `R` the terms with `|α_j|>1` are replaced by
`-ᾱ_jz/(1-ᾱ_jz) = 1 - \overline{w_j} = (1-x_j)+iy_j` (use `z̄=1/z`). For `|z|=1`, `|α|>1` gives `x_j<1/2`, and `|α_j|≤1` gives `x_j ≥ 1/2` (`2Re(z/(z-α)) - 1 = (1-|α|²)/|z-α|²`). So the imaginary parts of the sums agree and the real parts are `S=∑x_j`, `S'=∑max(x_j,1-x_j)`. As `max(x,1-x) ≥ |x|` for every real `x`, `S' ≥ |S|`. Hence `|zq'/q| ≤ |zR'/R|`, so `|q'(z)| ≤ |R'(z)|`. At the (finitely many) roots on the circle use continuity.
A convenient way in Lean: induct over the multiset of roots, or prove the claim for `logDeriv` with `Polynomial.Splits.eval_derivative_div_eval_of_ne_zero`.
**Conclusion**: the Mahler measure is monotone in the modulus on the circle: `M(q') ≤ M(R')` (if `q'≠0`: write both averages as interval integrals and use `intervalIntegral.integral_mono_ae`, off the finite set of zeros: `Real.circleAverage_mono` asks for the inequality at all points and `Real.log 0 = 0` breaks it; `q' ≠ 0` implies `R'≠0`). By Gauss–Lucas the roots of `R'` are in the closed disc (convex), so `M(R')=|lead R'| = d|lead R| = d·M(q)`.

## 2. `integral_posLog_derivative_le`
For `|w|=a` let `P_w = q - wX^n`. `XP_w'/n = Xq'/n - wX^n`. By step 1, `M(Xq'/n - wX^n) = M(X)M(P_w')/n ≤ M(P_w)`. Taking logarithms: if `P_w'≠0`,
`avg_z log|zq'(z)/n - wz^n| ≤ avg_z log|q(z) - wz^n|`. For `|z|=1`, `|zq'/n - wz^n| = |z^{1-n}q'(z)/n - w|` and `|q-wz^n| = |z^{-n}q(z)-w|`.
(`P_w' = q' - nwX^{n-1} = 0` for at most one `w`; `n ≥ 1`.)
Now average over `|w|=a`: `avg_{|w|=a}log|u-w| = log max(a,|u|) = log a + log⁺(|u|/a)`. After exchanging the averages we get the claim (`log a` cancels).
Exchange: `(θ,φ) ↦ log|u(θ) - ae^{iφ}|` is bounded above by `K=log(1+a+max|q|+max|q'|) ≥ 0`, the same for `q` and `zq'/n`; apply Tonelli (`lintegral`) to `K - log|…| ≥ 0`, which is measurable. All single averages are finite: in `w` by the formula; in `z` because `log‖polynomial‖` is circle integrable for a polynomial that is not `0`.
It is simplest to work with `lintegral` of `ENNReal.ofReal (K - log …)` and convert each inner integral.

## 3. `theorem4`
For `u ≥ 0`, `p>0`: `u^p = p²∫₀^∞ a^{p-1}log⁺(u/a)da`. Proof: for `u>0` substitute `a=us`: `p²u^p∫₀^1 s^{p-1}log(1/s)ds = u^p`. Antiderivative on `(0,u)`: `a^p(log(u/a)/p+1/p²)`, with limit `0` at `0` (`tendsto_log_mul_rpow_nhdsGT_zero`) and `u^p/p²` at `u`; the integrand is `0` for `a≥u` (`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto`). With `u=|q'(z)|/n`, `u=|q(z)|`, step 2 and Tonelli (nonnegative integrand): `∫|q'/n|^p ≤ ∫|q|^p`. Case `n=0`: `q'=0`, `0^p=0`.

## 4. `theorem4_sup`
If `n=0`, trivial. Let `a>0`, `a ≥ M`. The right side of step 2 is `0`, so the continuous function `log⁺(|q'|/(na)) ≥ 0` has integral `≤ 0`: it is `0`, `|q'| ≤ na`. `M ≥ 0`; if `M=0` let `a→0`.

## Implementation notes
* `|q'| ≤ |R'|` is proved off the roots of `q` only, so no continuity argument is used.
* The mean over `w`, `|w| = a`, uses Fubini for the integrable function `log |U θ - a e^{iφ}|`, not Tonelli.
* In `u^p = p²∫a^{p-1}log⁺(u/a)da` the antiderivative is used directly, without the substitution `a = us`.
