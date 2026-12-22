/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic

/-!
# M. Riesz's theorem on partial sums (M07)

The partial sums of the Fourier series are uniformly bounded in `L^p(𝕋)`, `1 < p < ∞`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ}

/-- The Fourier coefficient `(2π)⁻¹ ∫₀^{2π} g(e^{iθ}) e^{-ikθ} dθ`. -/
def circleCoeff (g : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, g (Circle.exp θ) * Complex.exp (-(k * θ * Complex.I))

/-- The analytic partial sum `∑_{k=0}^n ĝ(k) z^k`. -/
def partialSum (n : ℕ) (g : ℂ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (circleCoeff g k)

/-- A holomorphic polynomial is controlled by its real part, `1 < p ≤ 2`. -/
theorem circlePow_le_circlePow_re (hp : 1 < p) (hp2 : p ≤ 2) (F : ℂ[X]) (hF : (F.eval 0).im = 0) :
    circlePow p (F.eval ·) ≤
      2 / (p - 1) * circlePow p (fun z ↦ ((F.eval z).re : ℂ)) := by sorry

/-- **M. Riesz's theorem**: `‖∑_{k=0}^n ĝ(k) z^k‖_p ≤ C_p ‖g‖_p`, uniformly in `n`, `1 < p < ∞`. -/
theorem exists_circlePow_partialSum_le (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : ℂ → ℂ), ContinuousOn g (sphere 0 1) →
      circlePow p ((partialSum n g).eval ·) ≤ C * circlePow p g := by sorry

end MZ
