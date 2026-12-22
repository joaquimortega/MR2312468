/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic
public import TauCeti.Analysis.Complex.JensenFormula

/-!
# Hardy's convexity theorem and dilations of polynomials (M03)

Lemma 6, Lemma 7 and Corollary 8.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p R : ℝ} {f : ℂ → ℂ}

/-- **Lemma 6** (Hardy), monotonicity: `r ↦ ∫₀^{2π} |f(re^{iθ})|^p dθ` is increasing. -/
theorem lemma6_monotoneOn (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 R)) :
    MonotoneOn (fun r : ℝ ↦ circlePow p (fun z ↦ f (r * z))) (Ico 0 R) := by sorry

/-- **Lemma 6** (Hardy), convexity: `log ∫₀^{2π} |f(re^{iθ})|^p dθ` is a convex function of
`log r`. -/
theorem lemma6_logConvex (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 R)) {r₀ r₁ t : ℝ}
    (h₀ : r₀ ∈ Ioo 0 R) (h₁ : r₁ ∈ Ioo 0 R) (ht : t ∈ Icc (0 : ℝ) 1) :
    circlePow p (fun z ↦ f ((r₀ ^ (1 - t) * r₁ ^ t : ℝ) * z)) ≤
      circlePow p (fun z ↦ f (r₀ * z)) ^ (1 - t) * circlePow p (fun z ↦ f (r₁ * z)) ^ t := by sorry

/-- For `r ≥ 1` and `q` of degree at most `n`, `‖q(r·)‖_p ≤ r^n ‖q‖_p`. -/
theorem circlePow_dilate_le (hp : 0 < p) {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {r : ℝ}
    (hr : 1 ≤ r) :
    circlePow p (fun z ↦ q.eval (r * z)) ≤ (r ^ n) ^ p * circlePow p (q.eval ·) := by sorry

/-- **Lemma 7**, `0 < p < ∞`: the norms of `q` on the circles of radii between `n / (n + 1)` and
`(n + 1) / n` are comparable, with constant `e`. -/
theorem lemma7 (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.natDegree ≤ n) {r : ℝ}
    (hr : r ∈ Icc ((n : ℝ) / (n + 1)) ((n + 1) / n)) :
    Real.exp (-p) * circlePow p (q.eval ·) ≤ circlePow p (fun z ↦ q.eval (r * z)) ∧
      circlePow p (fun z ↦ q.eval (r * z)) ≤ Real.exp p * circlePow p (q.eval ·) := by sorry

/-- **Lemma 7**, `p = ∞`. -/
theorem lemma7_sup {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.natDegree ≤ n) {r : ℝ}
    (hr : r ∈ Icc ((n : ℝ) / (n + 1)) ((n + 1) / n)) :
    Real.exp (-1) * (⨆ z : Circle, ‖q.eval (z : ℂ)‖) ≤ ⨆ z : Circle, ‖q.eval (r * z : ℂ)‖ ∧
      (⨆ z : Circle, ‖q.eval (r * z : ℂ)‖) ≤
        Real.exp 1 * ⨆ z : Circle, ‖q.eval (z : ℂ)‖ := by sorry

/-- **Corollary 8**: `‖q‖_{L^p(𝕋)}^p` is comparable to `n ‖q‖_{L^p(C_n)}^p`, where `C_n` is the
annulus `1 - 1/n < |z| < 1 + 1/n`. -/
theorem corollary8 (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (q : ℂ[X]), 1 ≤ n → q.natDegree ≤ n →
      C⁻¹ * circlePow p (q.eval ·) ≤
          n * ∫ z in {z : ℂ | 1 - 1 / (n : ℝ) < ‖z‖ ∧ ‖z‖ < 1 + 1 / n}, ‖q.eval z‖ ^ p ∧
        n * ∫ z in {z : ℂ | 1 - 1 / (n : ℝ) < ‖z‖ ∧ ‖z‖ < 1 + 1 / n}, ‖q.eval z‖ ^ p ≤
          C * circlePow p (q.eval ·) := by sorry

end MZ
