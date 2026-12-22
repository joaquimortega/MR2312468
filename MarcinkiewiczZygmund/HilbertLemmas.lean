/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Comparison of dimensions (M11)

The inequality behind the necessary density condition (J. Ramanathan, T. Steger, *Incompleteness of
sparse coherent states*, Appl. Comput. Harmon. Anal. **2** (1995)), for a comparison with an
orthonormal system.

Copied from `DensitiesHarmonicMeasure/HilbertLemmas.lean` of the formalization of J. Ortega-Cerdà,
*Densities and harmonic measure* (MR2277823, commit `0331df1a`, Apache-2.0). See `VENDORED.md`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace MZ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι κ : Type*}

/-- Comparison for sampling: if every `g` with `‖g‖ ≤ 1` orthogonal to the `k i`, `i ∈ S`, satisfies
`|⟪e γ, g⟫| ≤ ε` for `γ ∈ J`, where the `e γ` are orthonormal, then `#J (1 - ε²) ≤ #S`. -/
theorem card_mul_le_of_forall_orthogonal {e : κ → H} (he : Orthonormal ℂ e) {S : Finset ι}
    {J : Finset κ} {k : ι → H} {ε : ℝ}
    (h : ∀ γ ∈ J, ∀ g : H, ‖g‖ ≤ 1 → (∀ i ∈ S, ⟪k i, g⟫_ℂ = 0) → ‖⟪e γ, g⟫_ℂ‖ ≤ ε) :
    (J.card : ℝ) * (1 - ε ^ 2) ≤ S.card := by
  classical
  let V : Submodule ℂ H := Submodule.span ℂ (S.image k : Set H)
  have hkV : ∀ i ∈ S, k i ∈ V := fun i hi ↦
    Submodule.subset_span (Finset.mem_image_of_mem k hi)
  let v := stdOrthonormalBasis ℂ V
  have hdim : Module.finrank ℂ V ≤ S.card :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  have h1 : ∀ γ ∈ J, 1 - ε ^ 2 ≤ ‖V.starProjection (e γ)‖ ^ 2 := by
    intro γ hγ
    set q := e γ - V.starProjection (e γ) with hq
    have hqV : q ∈ Vᗮ := V.sub_starProjection_mem_orthogonal _
    have hqε : ‖q‖ ≤ ε := by
      rcases eq_or_ne q 0 with h0 | h0
      · have := h γ hγ 0 (by simp) (by simp)
        simpa [h0] using this
      have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hg := h γ hγ ((‖q‖ : ℂ)⁻¹ • q) (by simp [norm_smul, hn]) fun i hi ↦ by
        rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal (hkV i hi) hqV, mul_zero]
      have heq : ⟪e γ, q⟫_ℂ = (‖q‖ : ℂ) ^ 2 := by
        have h2 : e γ = V.starProjection (e γ) + q := by rw [hq]; abel
        conv_lhs => rw [h2]
        rw [inner_add_left,
          Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem _) hqV, zero_add]
        exact inner_self_eq_norm_sq_to_K q
      rw [inner_smul_right, heq] at hg
      simpa [sq, hn] using hg
    have hpy := V.norm_sq_eq_add_norm_sq_starProjection (e γ)
    rw [he.1 γ, Submodule.starProjection_orthogonal_val] at hpy
    have : ‖q‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqε 2
    rw [← hq] at hpy
    linarith
  have h2 : ∀ x : H, ‖V.starProjection x‖ ^ 2 = ∑ m, ‖⟪x, (v m : H)⟫_ℂ‖ ^ 2 := by
    intro x
    rw [Submodule.starProjection_apply, Submodule.norm_coe, ← v.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [V.inner_orthogonalProjectionOnto_eq_of_mem_left, norm_inner_symm]
  calc (J.card : ℝ) * (1 - ε ^ 2) = ∑ _γ ∈ J, (1 - ε ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ J, ‖V.starProjection (e γ)‖ ^ 2 := Finset.sum_le_sum h1
    _ = ∑ m, ∑ γ ∈ J, ‖⟪e γ, (v m : H)⟫_ℂ‖ ^ 2 := by
      simp_rw [h2]
      rw [Finset.sum_comm]
    _ ≤ ∑ m, ‖(v m : H)‖ ^ 2 := Finset.sum_le_sum fun m _ ↦ he.sum_inner_products_le _
    _ = Module.finrank ℂ V := by
      have : ∀ m, ‖(v m : H)‖ = 1 := fun m ↦ v.orthonormal.1 m
      simp [this]
    _ ≤ S.card := by exact_mod_cast hdim

end MZ
