# M06 — `NoMinimal.lean` (Theorem 5)
Depends on: M01. Tau Ceti: `TauCeti.abs_sum_Icc_sin_div_le`: `|∑_{j=1}^m sin(jθ)/j| ≤ 1+2π`.

The printed proof builds the projections `Q_n : L¹ → 𝒫_n` with Poisson extensions and the separation of the points, takes a limit `Q : L¹ → H¹` and uses that there is no such projection. (The limit has to be taken in a weak sense, in the space of measures; the paper does not say it.) Averaging `Q_n` over the rotations gives the partial sums of the Fourier series, and one explicit function finishes. The separation, Lemma 7 and the limit are not needed.

## Common part
Let `m_n=n`. The points of `𝒵(n)` are different (`IsMZ.injective_of_m_eq`). For `u : ℂ → ℂ` let `Q[u] ∈ 𝒫_n` be the Lagrange interpolant of `u` at `𝒵(n)`; `Q` is linear, `Q[q]=q` on `𝒫_n`.
**Averaging lemma.** Let `u(z)=∑_{|k|≤n}c_kz^k` (Laurent polynomial on the circle), `u_θ(z)=u(e^{iθ}z)`. Then for `|z|=1`
`(2π)⁻¹∫₀^{2π}Q[u_θ](e^{-iθ}z)dθ = ∑_{k=0}^n c_kz^k`.
Proof: `Q[u_θ](e^{-iθ}z)=∑_kc_ke^{ikθ}Q[ζ^k](e^{-iθ}z)`. For `0≤k≤n`, `Q[ζ^k]=ζ^k` and the term is `c_kz^k`. For `k<0`, `Q[ζ^k]=∑_{l=0}^nb_{k,l}ζ^l` and the term is `∑_lc_kb_{k,l}z^le^{i(k-l)θ}`, with mean `0` since `k-l<0`.
Test function: `g(z)=∑_{1≤|k|≤n}z^k/k`, `g(e^{iθ})=2i∑_{k=1}^n sin(kθ)/k`, `|g| ≤ G:=2(1+2π)`.

## `theorem5_sup`
`|Q[g_θ](w)| ≤ C max_j|g(e^{iθ}z_{n,j})| ≤ CG`. By the averaging lemma at `z=1`: `H_n=∑_{k=1}^n1/k ≤ CG` for all `n`. Contradiction (`log_add_one_le_harmonic`).

## `theorem5`
Let `K(z)=∑_{|k|≤n}(1-|k|/(n+1))z^k = |∑_{k=0}^nz^k|²/(n+1) ≥ 0` (Fejér kernel), `∫₀^{2π}K=2π`. By the second inequality for `p=1`,
`∫₀^{2π}|Q[K_θ](e^{iφ})|dφ ≤ (C/(n+1))∑_jK(e^{iθ}z_{n,j})`, and integrating in `θ`, `∫∫|Q[K_θ](e^{iφ})|dφdθ ≤ 2πC`.
By the averaging lemma, `S(z)=∑_{k=0}^n(1-k/(n+1))z^k` satisfies `∫|S(e^{iφ})|dφ ≤ (2π)⁻¹∫∫|Q[K_θ](e^{i(φ-θ)})|dφdθ ≤ C` (rotation invariance in `φ`, Fubini for continuous functions).
On the other hand `|∫S\bar g dφ| = 2π∑_{k=1}^n(1-k/(n+1))/k = 2π(H_n - n/(n+1)) ≥ 2π(H_n-1)`, and it is `≤ G∫|S| ≤ GC`. Contradiction for `n` large.

## Implementation notes
* The average over the rotations is `integral_eval_interp`; the limit of the paper and the separation are not used (N-06, N-29).
* `theorem5` is split into `integral_norm_fejerPart_le` (the analytic parts of the Fejér kernels are bounded in `L¹`), `integral_fejerPart_mul_laurent_inv` and `sum_fejerCoeff_mul_inv` (the pairing with the bounded function `∑_{1≤|k|≤n}z^k/k` is a harmonic number minus a bounded term).
