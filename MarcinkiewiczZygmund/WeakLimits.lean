/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic

/-!
# Weak limits of separated sequences (M12)

Definition 16 in terms of points, and compactness.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {S : ℕ → Set ℝ} {Λ : Set ℝ} {δ : ℝ} {Z : TriangularFamily}

/-- Weak convergence in terms of points. -/
theorem weaklyConverges_iff :
    WeaklyConverges S Λ ↔ ∀ A ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (∀ x ∈ S k, |x| ≤ A → ∃ y ∈ Λ, |x - y| < ε) ∧
        ∀ y ∈ Λ, |y| ≤ A → ∃ x ∈ S k, |x - y| < ε := by sorry

/-- The weak limit of `δ`-separated sets is `δ`-separated. -/
theorem WeaklyConverges.separated (h : WeaklyConverges S Λ)
    (hS : ∀ᶠ k in atTop, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → δ ≤ |x - y|) :
    ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ |x - y| := by sorry

/-- Every sequence of sets of real numbers has a weakly convergent subsequence. -/
theorem exists_subseq_weaklyConverges (S : ℕ → Set ℝ) :
    ∃ (ψ : ℕ → ℕ) (Λ : Set ℝ), StrictMono ψ ∧ IsClosed Λ ∧ WeaklyConverges (S ∘ ψ) Λ := by sorry

/-- The sequences `Λ(n)` of a separated family are uniformly separated. -/
theorem TriangularFamily.IsSeparated.exists_lift_separated (hZ : Z.IsSeparated) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ x ∈ Z.lift n, ∀ y ∈ Z.lift n, x ≠ y → δ ≤ |x - y| := by sorry

end MZ
