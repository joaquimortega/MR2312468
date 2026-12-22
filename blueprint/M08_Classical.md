# M08 — `Classical.lean` ((1) and Example 2)
Depends on: M04, M07.

## `isMZ_rootsFamily_of_le`
Let `N=M_n+1 ≥ n+1`, `ω_j=e(2πj/N)`, `P=p.toReal∈(1,∞)`, `P'` the conjugate exponent.
**First inequality**, for degrees `≤ M_n`: for `M_n ≥ 1`, an open arc of length `1/M_n` contains at most `2` of the points: `|ω_j-ω_k|=2|sin(π(j-k)/N)| ≥ 4/N` for `j≠k` (`Complex.norm_exp_I_mul_ofReal_sub_one`, `Real.mul_le_sin`, `sin(π-x)=sin x`), and `arcCard_le_of_separated` gives `N/(4M_n)+1 ≤ 3/2`; `exists_sum_norm_eval_rpow_le` with degree `M_n`: `∑_j|q(ω_j)|^P ≤ C·2·M_n‖q‖_P^P ≤ 2CN‖q‖_P^P`. For `M_n=0`, `q=c`.
**Second inequality** (duality). Quadrature: `N⁻¹∑_jω_j^k = [N | k]`, so `(2π)⁻¹∫₀^{2π}t(e^{iθ})dθ = N⁻¹∑_jt(ω_j)` for `t(z)=∑_{|k|≤M_n}t_kz^k`. Let `q≠0` have degree `≤M_n`, and `g=|q|^{P-2}q` (`0` where `q=0`), continuous since `|g|=|q|^{P-1}`, `P>1`. `r=S_{M_n}g` (`partialSum`).
`∫|q|^P = ∫q\bar g = ∫q\bar r` (orthogonality: `q` has frequencies in `[0,M_n]`) `= (2π/N)∑_jq(ω_j)\overline{r(ω_j)} ≤ 2π(N⁻¹∑|q(ω_j)|^P)^{1/P}(N⁻¹∑|r(ω_j)|^{P'})^{1/P'}`, and by the first inequality for `P'` and M. Riesz's theorem, `(N⁻¹∑|r(ω_j)|^{P'})^{1/P'} ≤ C‖r‖_{P'} ≤ C'‖g‖_{P'} = C'‖q‖_P^{P-1}`. Divide by `‖q‖_P^{P-1}>0`: `‖q‖_P^P ≤ C''N⁻¹∑|q(ω_j)|^P`.

## `example2`
First part: `M_n=n+1`. Second part: let `W` be a subfamily with `m_n=n`, MZ with constant `C` for `P>1`. Its points are different (`IsMZ.injective_of_m_eq`), `n+1` of the `n+2` roots `ω_j`; let `ζ` be the missing one. `q(z)=∑_{k=0}^n(\bar ζz)^k`. For a root `ω≠ζ`, `η=\bar ζω` satisfies `η^{n+2}=1`, `η≠1`, so `q(ω)=(1-η^{n+1})/(1-η)=(1-η⁻¹)/(1-η)=-η⁻¹`, of modulus `1`. So the discrete norm is `1` and `‖q‖_P^P ≤ C`. On the other hand `|q(ζ)|^P=(n+1)^P ≤ C₁(n+1)‖q‖_P^P` (`exists_norm_eval_rpow_le`): `(n+1)^{P-1} ≤ C₁C` for all `n`, a contradiction.
(No rotation to `ζ=1` is needed; the paper's reduction rotates each generation.)

## Implementation notes
* The roots of unity and their spacing and orthogonality are in M01.
* `∫q ḡ = ∫q r̄` is the self-adjointness of the partial sum operator (M07), since `S_n q = q`.
* For `M_n ≥ 1` the number of points in an arc of length `1/M_n` is bounded by `2`.
