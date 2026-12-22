/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Hardy

/-!
# The Plancherel-Pólya inequality (M04)

Theorem 9, first for one finite family of points, with explicit dependence on the number of points
in the arcs of length `1 / n`. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ} {Z : TriangularFamily}

/-- If every arc of length `1 / n` contains at most `A` of the points `z_j`, then
`∑ |q(z_j)|^p ≤ C A n ‖q‖_p^p` for the polynomials of degree at most `n`. -/
theorem exists_sum_norm_eval_rpow_le (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {ι : Type} [Fintype ι] (z : ι → Circle) (A : ℝ),
      (∀ x, (arcCard z x (1 / n) : ℝ) ≤ A) → ∀ q : ℂ[X], q.natDegree ≤ n →
        ∑ j, ‖q.eval (z j : ℂ)‖ ^ p ≤ C * A * n * circlePow p (q.eval ·) := by sorry

/-- Nikolskii's inequality: `|q(w)|^p ≤ C (n + 1) ‖q‖_p^p` on the circle. -/
theorem exists_norm_eval_rpow_le (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n → ∀ w : Circle,
      ‖q.eval (w : ℂ)‖ ^ p ≤ C * (n + 1) * circlePow p (q.eval ·) := by sorry

/-- Conversely, if `∑ |q(z_j)|^p ≤ B ‖q‖_p^p` for the polynomials of degree at most `n`, then every
arc of length `1 / n` contains at most `C B / n` points. -/
theorem exists_arcCard_le (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {ι : Type} [Fintype ι] (z : ι → Circle) (B : ℝ),
      (∀ q : ℂ[X], q.natDegree ≤ n →
        ∑ j, ‖q.eval (z j : ℂ)‖ ^ p ≤ B * circlePow p (q.eval ·)) →
      ∀ x, (arcCard z x (1 / n) : ℝ) ≤ C * B / n := by sorry

/-- **Theorem 9** (Plancherel-Pólya). Condition (6) characterizes the families that satisfy the
first Marcinkiewicz-Zygmund inequality (7), for each `1 ≤ p < ∞`. -/
theorem theorem9 (hp : 1 ≤ p) : Z.HasBoundedCount ↔ IsPlancherelPolya p Z := by sorry

end MZ
