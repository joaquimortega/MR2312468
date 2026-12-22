/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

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

/-- If the second inequality holds in `L²` for the degrees at most `κ n`, then
`D⁻(𝒵) ≥ κ / 2π`. -/
theorem le_lowerDensity_of_revIneq (hZ : Z.IsSeparated) {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (h : RevIneq Z 2 κ C) : ENNReal.ofReal (κ / (2 * π)) ≤ Z.lowerDensity := by sorry

end MZ
