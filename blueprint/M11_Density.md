# M11 — `Density.lean` (necessary density condition)
Depends on: M10. Vendored: `card_mul_le_of_forall_orthogonal` (MR2277823, `HilbertLemmas.lean`, commit `0331df1a`): if `(e_γ)` is orthonormal and every `g`, `‖g‖≤1`, orthogonal to `k_i`, `i∈S`, satisfies `|⟨e_γ,g⟩| ≤ ε` for `γ∈J`, then `#J(1-ε²) ≤ #S`.

Fix `n≥1` and `d=⌊κn⌋₊`. Let `H=EuclideanSpace ℂ (Fin (d+1))`, identified with the polynomials of degree `≤d` by the coefficients: `g ↔ q_g=∑g_kX^k`, `‖g‖²=(2π)⁻¹∫|q_g|²` (Parseval). For `w` on the circle let `k_w∈H`, `(k_w)_k=\bar w^k`: `⟨k_w,g⟩=q_g(w)`, `‖k_w‖²=d+1`, `⟨k_w,k_v⟩=∑_k(w\bar v)^k`.
**Lattice**: for `w_l=e(2πl/(d+1))`, the vectors `e_l=(d+1)^{-1/2}k_{w_l}` are orthonormal. (The paper uses the roots of order `n` in the space of dimension `n+1`; for an orthogonal basis the order must be `n+1`.)
**Frame**: `circlePow 2 q_g = 2π‖g‖²`, so `RevIneq` says `c‖g‖² ≤ ∑_j|⟨k_{z_j},g⟩|²` with `c=2π(n+1)/C`.
**Dual frame (abstract lemma, private)**: `H` finite-dimensional, `k:ι→H`, `ι` finite, `c>0`, `c‖g‖² ≤ ∑_i|⟨k_i,g⟩|²`. There are `d_i∈H` with `x=∑_i⟨k_i,x⟩d_i`, hence `⟨x,g⟩=∑_i\overline{⟨k_i,x⟩}⟨d_i,g⟩`, and `∑_i|⟨d_i,g⟩|² ≤ c⁻¹‖g‖²`. Proof: `T g=∑_i⟨k_i,g⟩k_i` is self-adjoint, `⟨Tg,g⟩ ≥ c‖g‖²`, so injective, so bijective. `d_i=T⁻¹k_i`. `∑_i|⟨d_i,g⟩|²=∑_i|⟨k_i,T⁻¹g⟩|²=⟨T T⁻¹g,T⁻¹g⟩=⟨g,T⁻¹g⟩ ≤ ‖g‖‖T⁻¹g‖`, and `c‖T⁻¹g‖² ≤ ⟨g,T⁻¹g⟩ ≤ ‖g‖‖T⁻¹g‖` gives `‖T⁻¹g‖ ≤ c⁻¹‖g‖`.
**Localization.** Let `S={j: z_j∈ arc (x,x+L)}` and let `w=e(t)`, `t∈[x+r/n,x+L-r/n]`. If `g⊥d_j` for `j∈S`, `‖g‖≤1`: `|⟨k_w,g⟩| ≤ (∑_{j∉S}|⟨k_{z_j},k_w⟩|²)^{1/2}(c⁻¹)^{1/2}`. For `j∉S`, `z_j=we(θ_j)`, `|θ_j|≤π`, `|θ_j| ≥ r/n`. `|⟨k_{z_j},k_w⟩| = |∑_{k=0}^d(z_j\bar w)^k| ≤ 2/|z_j\bar w-1| ≤ π/|θ_j|`.
**Tail sum (private)**: if the `θ_j` are different with `|θ_j-θ_k| ≥ δ` and `|θ_j| ≥ ρ>0`, then `∑1/θ_j² ≤ 2∑_{i≥0}(ρ+iδ)^{-2} ≤ 2(ρ^{-2}+(ρδ)^{-1})`. (Order the positive ones; or `i(j)=⌊(|θ_j|-ρ)/δ⌋` is injective on each sign and `|θ_j| ≥ ρ+i(j)δ`; compare with a telescopic sum: `(ρ+iδ)^{-2} ≤ δ⁻¹((ρ+(i-1)δ)⁻¹-(ρ+iδ)⁻¹)` for `i≥1`.) Here `δ=ε₀/n`, `ρ=r/n`: `∑ ≤ 2n²(r^{-2}+(rε₀)⁻¹)`.
So `|⟨k_w,g⟩|² ≤ π²·2n²(r^{-2}+(rε₀)⁻¹)·C/(2π(n+1))` and `|⟨e_l,g⟩|²=|⟨k_{w_l},g⟩|²/(d+1) ≤ C₁(r^{-2}+(rε₀)⁻¹)` with `C₁=C₁(C,κ)`, since `d+1 ≥ κn`. Given `ε`, choose `r=r(ε)` with the right side `≤ε²`, independent of `n`.
**Count.** `J`: the `l∈Fin(d+1)` such that `w_l` has an argument `t` in the closed interval `[x+r/n,x+L-r/n]`, for `L ≤ 2π`. `#J ≥ (d+1)(L-2r/n)/(2π)-1`. (The integers `l'` in an interval of length `λ=(d+1)(L-2r/n)/2π ≤ d+1` are at least `λ-1`, and different modulo `d+1`; careful with `λ=d+1`, a closed interval could contain two congruent ends: use a half-open interval.) So `#S ≥ (1-ε²)((d+1)(L-2r/n)/(2π)-1)`; `#S=arcCount n x L`.
**Density.** `L=R/n`, `n ≥ R/2π`, `d+1≥κn`: `arcCount n x (R/n) ≥ (1-ε²)(κ(R-2r)/(2π)-1)` for all `x`. Divide by `R`, `liminf_n` (constant bound), `liminf_{R→∞}`: `≥ (1-ε²)κ/(2π)`; `ε→0`.
In `ℝ≥0∞`: `TriangularFamily.ofReal_le_lowerDensity` (already proved in the file; M15 uses it also).

## Implementation notes
* The proof follows the text above. The helper lemmas are private: `coeffPoly`, `kernelVec`, `circlePow_two_coeffPoly` (Parseval of M01), `orthonormal_kernelVec_unityRoot` (orthogonality of M01), `exists_dualFrame`, `sum_inv_sq_le`, `norm_sq_eval_le_of_orthogonal`, `exists_unityRoot_finset`, `le_arcCount_of_revIneq`.
* The count of the roots of unity in an arc is `le_arcCount_rootsFamily` (M01), for the open arc.
* From `Localization.lean` only the definition `RevIneq` is used.
