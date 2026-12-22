/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.PlancherelPolya
public import MarcinkiewiczZygmund.Riesz

/-!
# The classical inequalities, and Example 2 (M08)

The roots of unity, `1 < p < ∞`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ≥0∞}

/-- **The classical Marcinkiewicz-Zygmund inequalities** (1), `1 < p < ∞`: the roots of unity of
order `M n + 1`, with `M n ≥ n`, are a Marcinkiewicz-Zygmund family. The inequality (1) is the case
`M n = n`. -/
theorem isMZ_rootsFamily_of_le (hp : 1 < p) (hp' : p ≠ ∞) {M : ℕ → ℕ} (hM : ∀ n, n ≤ M n) :
    IsMZ p (rootsFamily M) := by sorry

/-- **Example 2.** The roots of unity of order `n + 2` are a Marcinkiewicz-Zygmund family for `L^p`,
`1 < p < ∞`, that contains no minimal one. -/
theorem example2 (hp : 1 < p) (hp' : p ≠ ∞) :
    IsMZ p (rootsFamily fun n ↦ n + 1) ∧
      ¬ ∃ W : TriangularFamily, W.IsSubfamily (rootsFamily fun n ↦ n + 1) ∧ (∀ n, W.m n = n) ∧
        IsMZ p W := by sorry

end MZ
