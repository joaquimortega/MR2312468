/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.WeakLimits
public import TauCeti.Analysis.Complex.Liouville
public import TauCeti.Analysis.Complex.PhragmenLindelof.Basic

/-!
# From polynomials to the Bernstein class (M13)

If `𝒵` is a Marcinkiewicz-Zygmund family for `L^∞`, all its weak limits are uniqueness sets for the
Bernstein class.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {Z : TriangularFamily} {f h : ℂ → ℂ} {Λ : Set ℝ}

/-- `|f(z)| ≤ M e^{π |Im z|}` for the functions of the Bernstein class bounded by `M` on `ℝ`. -/
theorem MemBernstein.norm_le (hf : MemBernstein f) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) :
    ‖f z‖ ≤ M * Real.exp (π * |z.im|) := by sorry

theorem memBernstein_of_norm_le (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M * Real.exp (π * |z.im|)) : MemBernstein f := by sorry

/-- Periodization: a function of the Bernstein class that decays like `1 / x²` is the limit of
`e^{-iπw} q_n(e^{2πiw/n})`, with `q_n` a polynomial of degree at most `n`, uniformly on
`[-n/2, n/2]`. -/
theorem MemBernstein.exists_polynomial (hh : MemBernstein h) {A : ℝ}
    (hA : ∀ x : ℝ, (1 + x ^ 2) * ‖h x‖ ≤ A) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ q : ℂ[X], q.natDegree ≤ n ∧ ∀ x : ℝ, |x| ≤ n / 2 →
      ‖q.eval (Circle.exp (2 * π * x / n) : ℂ) - Circle.exp (π * x) * h x‖ ≤ C / n ^ 2 := by sorry

/-- The sampling inequality on a weak limit, for the functions of the Bernstein class that decay
like `1 / |x|`. -/
theorem IsMZWith.norm_le_of_isWeakLimit {C : ℝ} (hC : 0 < C) (hZ : IsMZWith ∞ C Z)
    (hΛ : Z.IsWeakLimit Λ) (hh : MemBernstein h) {A : ℝ} (hA : ∀ x : ℝ, (1 + |x|) * ‖h x‖ ≤ A)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : ∀ t ∈ Λ, ‖h t‖ ≤ s) (x : ℝ) : ‖h x‖ ≤ C * s := by sorry

/-- The first half of Theorem 19: the weak limits of a Marcinkiewicz-Zygmund family for `L^∞` are
uniqueness sets for the Bernstein class. -/
theorem IsMZ.isUniquenessSet_of_isWeakLimit (hZ : IsMZ ∞ Z) (hΛ : Z.IsWeakLimit Λ) :
    IsUniquenessSet {f | MemBernstein f} Λ := by sorry

end MZ
