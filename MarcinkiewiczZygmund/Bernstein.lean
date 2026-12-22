/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic
public import TauCeti.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Bernstein's inequality in `L^p`, `0 < p ≤ ∞` (M02)

Theorem 4 for all `p > 0`, with the constant `n`, from Mahler's inequality `M(q') ≤ n M(q)` for the
Mahler measure.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ}

/-- **Mahler's inequality** `M(q') ≤ n M(q)` for polynomials of degree at most `n`. -/
theorem mahlerMeasure_derivative_le {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) :
    q.derivative.mahlerMeasure ≤ n * q.mahlerMeasure := by sorry

/-- The inequality `∫ log⁺ (|q'| / (n a)) ≤ ∫ log⁺ (|q| / a)`. -/
theorem integral_posLog_derivative_le {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.natDegree ≤ n)
    {a : ℝ} (ha : 0 < a) :
    ∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖q.derivative.eval (Circle.exp θ : ℂ)‖ / (n * a)) ≤
      ∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖q.eval (Circle.exp θ : ℂ)‖ / a) := by sorry

/-- **Theorem 4** (Bernstein, Zygmund; Arestov for `p < 1`), `0 < p < ∞`: `‖q'‖_p ≤ n ‖q‖_p` for the
polynomials `q` of degree at most `n`. -/
theorem theorem4 (hp : 0 < p) {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) :
    circlePow p (q.derivative.eval ·) ≤ (n : ℝ) ^ p * circlePow p (q.eval ·) := by sorry

/-- **Theorem 4** (Bernstein), `p = ∞`. -/
theorem theorem4_sup {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {M : ℝ}
    (hM : ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤ M) (z : Circle) :
    ‖q.derivative.eval (z : ℂ)‖ ≤ n * M := by sorry

end MZ
