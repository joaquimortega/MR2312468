# M05 — `Perturbation.lean` (Lemma 12, Theorem 11)
Depends on: M02, M04.

## Lemma 12, `p<∞`
Write `P=p.toReal ≥ 1`. Let `𝒵` satisfy Definition 1 with `C`. By `exists_arcCard_le` with `B=C(m_n+1)`, `arcCard(𝒵(n);x,1/n) ≤ A_n:=C₁C(m_n+1)/n` for `n ≥ 1`, with `C₁=C₁(P)`.
Let `ε ≤ 1/π` and `|z_j-z_j^*| ≤ ε/n`; `z_j^*=z_je(t_j)`, `|t_j| ≤ (π/2)ε/n ≤ 1/(2n)`. `|q(z_j)-q(z_j^*)| ≤ |t_j| max_{s∈[0,1]}|q'(z_je(st_j))|` (mean value inequality along the arc, `Convex.norm_image_sub_le_of_norm_deriv_le`, for `s ↦ q(z_je(st_j))`), and the maximum over the compact arc is attained at a point `z̃_j` with `|arg(z̃_j/z_j)| ≤ 1/(2n)`.
(Paper: "there are points in between", which for complex functions is this statement.) The points `z̃_j` in an arc of length `1/n` come from `z_j` in the concentric open arc of length `2/n+`; so `arcCard(z̃;x,1/n) ≤ 3A_n` (`arcCard_le_mul`, `L=2/n<3/n`; put the open arc `(x-1/(2n), x+1/n+1/(2n))`: `t̃∈(x,x+1/n)` gives `t=t̃-st_j` in it only if `|st_j|≤1/(2n)`, non-strict is enough because `t̃` is in the open arc).
By `exists_sum_norm_eval_rpow_le` for `q'` (degree `≤ n`) and Theorem 4: `∑_j|q'(z̃_j)|^P ≤ C₂·3A_n·n·n^P‖q‖_P^P`. So
`(m_n+1)⁻¹∑_j|q(z_j)-q(z_j^*)|^P ≤ C₃ε^P‖q‖_P^P ≤ C₃Cε^P (m_n+1)⁻¹∑_j|q(z_j)|^P`, with `C₃=C₃(P,C)`.
By Minkowski (`Real.Lp_add_le` / `Lp` norm on `Fin`), the discrete norms `N`, `N^*` satisfy `|N-N^*| ≤ (C₃C)^{1/P}εN ≤ N/2` if `ε` is small. So `N/2 ≤ N^* ≤ 2N`, and `C'=2^PC`.
For `n=0`, `ε/0=0`, so `z_j^*=z_j`.

## Lemma 12, `p=∞`
`|q(z_j)-q(z_j^*)| ≤ |t_j|n‖q‖_∞ ≤ (π/2)ε‖q‖_∞` (Theorem 4, `p=∞`), `‖q‖_∞ ≤ C max|q(z_j)| ≤ C(max|q(z_j^*)|+(π/2)ε‖q‖_∞)`. With `C(π/2)ε ≤ 1/2`: `C'=2C`. Take `ε` as the value of the corresponding case.

## Theorem 11
Let `ε₀`, `C'` be from Lemma 12 for the constant `C` of `𝒵`, and `ε=min(ε₀,1/π)` (Lemma 12 applies, as `ε/n≤ε₀/n`). For `n≥1` choose a maximal subset `E_n ⊂ Fin(m_n+1)` with `|z_j-z_k| ≥ ε/n` for `j≠k∈E_n` (`Finset.exists_maximal` or strong induction on finsets; nonempty). For every `j` there is `σ(j)∈E_n` with `|z_j-z_{σ(j)}| ≤ ε/n` (maximality; if `j∈E_n`, `σ(j)=j`). For `n=0`, `E_0={0}`. `𝒵'(n)` = the points of `E_n`, enumerated (`m'_n+1=#E_n ≥ 1`, `Finset.equivFin`/`orderEmbOfFin`). It is a subfamily and separated with constant `ε`.
**Second inequality.** By Lemma 12 the family `z^*_{n,j}=z_{n,σ(j)}`, *with repetitions*, is MZ, with constant `C'`: this is what the paper does "by hand" (it says that the Lemma cannot be applied; for indexed families it can). For `p=∞`: `max_j|q(z^*_j)| ≤ max_{𝒵'(n)}|q|`. For `p<∞`, the number of `j` with `σ(j)=k` is at most the number of points `z_j` with `|z_j-z_k| ≤ ε/n`, `≤ 3A_n = C(m_n+1)/n` (use `ε ≤ 1/π` and an arc of length `2/n`). So
`‖q‖_P^P ≤ C'(m_n+1)⁻¹·(C(m_n+1)/n)∑_{𝒵'(n)}|q|^P = (C''/n)∑_{𝒵'(n)}|q|^P`, and `m'_n+1 ≤ C(n+1) ≤ 2Cn` (`exists_card_le` for `𝒵'`).
For `n=0`: `q=c`, `‖q‖_P^P=2π|c|^P`, any subfamily.
**First inequality** (`p<∞`): `𝒵'` is separated, so `arcCount ≤ A` (`exists_arcCount_le`) and `∑_{𝒵'(n)}|q|^P ≤ C A n‖q‖_P^P`; and `m'_n+1 ≥ n` because the second inequality in the form just proved shows that a polynomial of degree `≤n` vanishing on `𝒵'(n)` is `0` (or: `n/(m'_n+1) ≤ 1` follows by testing with `∏(X-z)`, as in `IsMZ.le_m`). Divide by `m'_n+1`.

## Implementation notes
* Lemma 12, `p<∞`: `ε = 1/(πK)` with `K = max 1 (3C₁C₂C²)`, and `C' = 2^P C` (`lemma12_fin`); `p=∞`: `ε = 1/(πC)`, `C' = 2C` (`lemma12_top`).
* Theorem 11: the separated set is one of maximal cardinality (`exists_separated_subset`); for `n = 0` it is the whole generation, as `ε/0 = 0`. The second inequality on the subfamily is `circlePow_le_of_fibres`, and `n ≤ m'_n` follows from it applied to a polynomial vanishing on the generation.
