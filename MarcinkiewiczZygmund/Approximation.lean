/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic

/-!
# Approximation of continuous functions by trigonometric polynomials (M09)

Proposition 3.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {Z : TriangularFamily}

/-- **Proposition 3.** Let `𝒵` be a Marcinkiewicz-Zygmund family for `L^∞` and `f ∈ C(𝕋)`. If `u n`
is a trigonometric polynomial of degree `n` that minimizes `max_{z ∈ 𝒵(2n)} |u n (z) - f(z)|`, then
`u n → f` uniformly. -/
theorem proposition3 (hZ : IsMZ ∞ Z) (f : C(Circle, ℂ)) (u : ℕ → Circle → ℂ)
    (hu : ∀ n, IsTrigPoly n (u n))
    (hmin : ∀ n v, IsTrigPoly n v →
      (⨆ j, ‖u n (Z.pt (2 * n) j) - f (Z.pt (2 * n) j)‖) ≤
        ⨆ j, ‖v (Z.pt (2 * n) j) - f (Z.pt (2 * n) j)‖) :
    TendstoUniformly u f atTop := by sorry

end MZ
