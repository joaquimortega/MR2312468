# M04 — `PlancherelPolya.lean` (Theorem 9)
Depends on: M01, M03.

## 1. `exists_sum_norm_eval_rpow_le`
Submean property on discs: for `|w|=1`, `|q(w)|^p ≤ (n²/π)∫_{D(w,1/n)}|q|^p dm` (`AnalyticOnNhd.norm_rpow_le_setAverage_ball`, `TauCeti.Analysis.Complex.JensenFormula`; `Complex.volume_ball`). Sum over `j`:
`∑_j|q(z_j)|^p ≤ (n²/π)∫_{C_n} N(ζ)|q(ζ)|^p dm(ζ)`, `N(ζ)=#{j: |z_j-ζ|<1/n}`; for `|w|=1`, `D(w,1/n) ⊂ C_n` up to the null set `{0}` (`n=1`).
`N(ζ) ≤ 9A`: if `N(ζ)≠0` fix one `j₀`; the other points satisfy `|z_j-z_{j₀}|<2/n`, so `z_j=z_{j₀}e(t)` with `|t| ≤ (π/2)(2/n)=π/n` (chord estimate), so they lie in the open arc of length `8/n>2π/n` around `z_{j₀}`; `arcCard_le_mul` with `N=9` gives the bound. With Corollary 8, `∑ ≤ (n²/π)·9A·(C₈/n)‖q‖_p^p`.
All integrals are of continuous functions over bounded sets; exchange of a finite sum and the integral.

## 2. `exists_norm_eval_rpow_le`
For `n≥1` apply 1 with `ι=Unit`, `A=1`. For `n=0`, `q=c` and `‖q‖_p^p=2π|c|^p`.

## 3. `exists_arcCard_le`
**The printed proof uses `q_m=(z^m-1)/(m(z-1))` and `‖q_m‖_p^p ≃ 1/m`, "because the roots of unity are the prototypical M–Z family". This is false for `p=1` (`‖q_m‖_1 ≃ (log m)/m`).** The square of the polynomial repairs it, and Bernstein's inequality is not needed.
Let `a` be the localizer with `K=n`, `w=e(x+1/(2n))` the centre of the arc, `q(z)=a(w̄z)` (`Polynomial.comp (C w̄ * X)`, or `Polynomial.scaleRoots`-like; degree `≤n`). For `z_j=e(t)`, `t∈(x,x+1/n)`: `|t-x-1/2n| ≤ 1/2n`, so `|q(z_j)| ≥ 1/4`. So `4^{-p}·arcCard ≤ ∑|q(z_j)|^p ≤ B‖a‖_p^p ≤ 4πB/(n+1)`. `B≥0` by the hypothesis with `q=1`. `C=4^{p+1}π`.

## 4. `theorem9`
(⇒) From (6), `arcCard(𝒵(n);x,1/n) ≤ A:=C(m_n+1)/n`. By 1, `∑_j ≤ C₁·C(m_n+1)‖q‖_p^p`; divide by `m_n+1`. For `n=0`, `q=c`: `|c|^p = ‖c‖_p^p/2π`. Take the maximum of the constants (`C ≥ 0` as the count is `≥0`).
(⇐) (7) gives `∑_j|q(z_j)|^p ≤ C(m_n+1)‖q‖_p^p`; by 3, `arcCount ≤ C₃C(m_n+1)/n`.

## Implementation notes
* In the count of the points near `ζ` the angle bound is `exists_eq_mul_circleExp_of_norm_le` (M01).
* The test polynomial of the converse is the localizer of M01, rotated to the centre of the arc (N-09).
