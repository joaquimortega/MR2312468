/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Bernstein
public import MarcinkiewiczZygmund.PlancherelPolya

/-!
# Stability under perturbations, and separated subfamilies (M05)

Lemma 12 and Theorem 11.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ≥0∞} {Z : TriangularFamily}

/-- **Lemma 12.** There are `ε > 0` and `C'`, depending only on `p` and `C`, such that a
perturbation `𝒵^*` with `|z_{n,j} - z^*_{n,j}| ≤ ε / n` of a Marcinkiewicz-Zygmund family with
constant `C` is a Marcinkiewicz-Zygmund family with constant `C'`. -/
theorem lemma12 (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C) :
    ∃ ε C' : ℝ, 0 < ε ∧ 0 < C' ∧ ∀ Z : TriangularFamily, IsMZWith p C Z →
      ∀ pt' : (n : ℕ) → Fin (Z.m n + 1) → Circle,
        (∀ n j, ‖(Z.pt n j : ℂ) - pt' n j‖ ≤ ε / n) → IsMZWith p C' ⟨Z.m, pt'⟩ := by sorry

/-- **Theorem 11.** A Marcinkiewicz-Zygmund family contains a separated Marcinkiewicz-Zygmund
subfamily. -/
theorem theorem11 (hp : 1 ≤ p) (h : IsMZ p Z) :
    ∃ Z' : TriangularFamily, Z'.IsSubfamily Z ∧ Z'.IsSeparated ∧ IsMZ p Z' := by sorry

end MZ
