/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.HilbertLemmas
public import MarcinkiewiczZygmund.Localization

/-!
# The necessary density condition (M11)

Comparison of dimensions (Ramanathan and Steger) for `p = 2`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {Z : TriangularFamily}

/-- A lower bound for the lower density: it is enough to count up to a constant `B`. -/
theorem TriangularFamily.ofReal_le_lowerDensity (Z : TriangularFamily) {a B R₀ : ℝ}
    (h : ∀ R : ℝ, R₀ ≤ R → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, a * R - B ≤ Z.arcCount n x (R / n)) :
    ENNReal.ofReal a ≤ Z.lowerDensity := by
  have h1 : Tendsto (fun R : ℝ ↦ ENNReal.ofReal ((a * R - B) / R)) atTop
      (𝓝 (ENNReal.ofReal a)) := by
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun R : ℝ ↦ a - B * R⁻¹) atTop (𝓝 (a - B * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul B)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    field_simp
  rw [← h1.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop R₀, eventually_gt_atTop 0] with R hR hR0
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h R hR] with n hn
  rw [ENNReal.ofReal_div_of_pos hR0]
  gcongr
  refine le_iInf₂ fun x _ ↦ ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hn x)

/-- If the second inequality holds in `L²` for the degrees at most `κ n`, then
`D⁻(𝒵) ≥ κ / 2π`. -/
theorem le_lowerDensity_of_revIneq (hZ : Z.IsSeparated) {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (h : RevIneq Z 2 κ C) : ENNReal.ofReal (κ / (2 * π)) ≤ Z.lowerDensity := by sorry

end MZ
