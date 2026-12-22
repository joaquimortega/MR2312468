# M10 — `Localization.lean` (Lemma 14)
Depends on: M04.
This module replaces, in the proof of Theorem 13 and in Lemma 14, the functions `g_j(w)` given by the Hahn–Banach theorem (whose measurability in `w` is not discussed in the paper) and the interpolation of the operators `R_n^{-1}` between `L¹` and `L^∞` (which are defined on subspaces, so that the Riesz–Thorin theorem does not apply directly).

## `IsSeparated.isMZ_iff`
`A`: bound of `arcCount` (`exists_arcCount_le`); `m_n+1 ≤ C₀(n+1)` (`exists_card_le`).
(⇒) `IsMZ.le_m`; `C/(m_n+1) ≤ C/(n+1)`. (⇐) `C/(n+1) ≤ CC₀/(m_n+1)`; first inequality: for `n≥1`, `∑_j|q(z_j)|^P ≤ C₁An‖q‖_P^P ≤ C₁A(m_n+1)‖q‖_P^P`; `n=0`: constants. `p=∞`: only the second one. The hypothesis on degrees: `(q.natDegree:ℝ) ≤ 1*n ↔ q.natDegree ≤ n`.

## `RevIneq.exists_of_lt`
Let `κ'<κ''<κ`, `κ''=(κ+κ')/2`. It is enough to prove (i) `Rev(p,κ) ⟹ Rev(∞,κ'')` for `p<∞`, (ii) `Rev(∞,κ'') ⟹ Rev(s,κ')` for `s<∞`; and `Rev` is monotone in `κ`.
Localizer: for `σ>0` and `n`, let `a` be the polynomial of `exists_localizer` with `K=⌊σn⌋₊`; `K+1 ≥ σn` and `K+1≥1`, so `K+1 ≥ c(n+1)` with `c=min(σ,1)/2`. So `circlePow s a ≤ C/(n+1)` for `s≥1`.
(ii) `σ=κ''-κ'`, `deg r ≤ κ'n`, `|w|=1`, `q(z)=r(z)a(w̄z)`: `deg q ≤ κ''n`, `q(w)=r(w)`. So `|r(w)| ≤ C max_j|r(z_j)||a(w̄z_j)|` and, for `S=s.toReal≥1`,
`|r(w)|^S ≤ C^S∑_j|r(z_j)|^S|a(w̄z_j)|^S`. Integrate in `w` (`circlePow_mul_inv`: `w̄z_j=z_jw⁻¹`): `‖r‖_S^S ≤ C^S‖a‖_S^S∑_j|r(z_j)|^S ≤ (C'/(n+1))∑_j|r(z_j)|^S`.
(i) `σ=κ-κ''`, `P=p.toReal`. With `q` as before, `|r(w)|^P=|q(w)|^P ≤ C(N+1)‖q‖_P^P` where `N=⌊κn⌋₊ ≥ deg q` (`exists_norm_eval_rpow_le`) `≤ C'∑_j|r(z_j)|^P|a(w̄z_j)|^P ≤ C' max_j|r(z_j)|^P ∑_j|a(w̄z_j)|^P`. The last sum is bounded: for `n≥1` by `exists_sum_norm_eval_rpow_le` with degree `N'=max(K,n)`, points `z_j`, arcs of length `1/N' ≤ 1/n` (`arcCard_mono`) and `‖a‖_P^P ≤ C/(n+1)`: `≤ C₁AN'C/(n+1) ≤ C''`; for `n=0` there are `m_0+1` terms `≤1`. Take `P`-th roots.

## `lemma14`
`IsMZ p 𝒵 ⟹ Rev(p,1) ⟹ Rev(s,(1+δ/2)/(1+δ))`. With `N=⌊n(1+δ)⌋`, `N ≥ n(1+δ)-1`; if `deg q ≤ n` we need `n ≤ N(1+δ/2)/(1+δ)`, which holds for `n ≥ n₀(δ)`. For `n<n₀` use finitely many constants: `N ≥ n`, and `𝒵(N)` controls degree `N ≥ n` by `IsMZ p 𝒵` itself: for each `n` there is a constant for the exponent `s`, since a polynomial of degree `≤n` vanishing on `𝒵(N)` is zero (`exists_forall_norm_eval_le_of_injective`, points of separated families are different for `N≥1`, `n ≤ N ≤ m_N`). `𝒵'` is separated: `|z_j-z_k| ≥ ε/N ≥ (ε/(1+δ))/n` for `n≥1`; for `n=0` no condition. Then apply `isMZ_iff` to `𝒵'` (`n ≤ N ≤ m_N`). A way to treat the small `n` once: private lemma "if `𝒵'` is separated with `n ≤ m'_n`, and the inequality of `RevIneq 𝒵' s 1 C` holds for `n≥n₀`, then it holds for all `n` with another constant". Treat `n=0` separately: `𝒵(0)` can have repeated points, but `q` is a constant and `circlePow s q=2π|c|^s`.

## Implementation notes
* In `lemma14` the small degrees are treated one at a time (`exists_bound_of_degree_le`), and the finitely many constants are added.
* From `L^p` to `L^∞` Nikolskii's inequality is applied with the degree of the product polynomial.
