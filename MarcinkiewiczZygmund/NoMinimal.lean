/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.DirichletSineSum

/-!
# There are no minimal families for `p = 1` and `p = ∞` (M06)

Theorem 5, by averaging the interpolation operators over the rotations.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {Z : TriangularFamily}

/-- **Theorem 5.** There are no minimal Marcinkiewicz-Zygmund families (`m_n = n`) for `p = 1`. -/
theorem theorem5 (hm : ∀ n, Z.m n = n) : ¬ IsMZ 1 Z := by sorry

/-- There are no minimal Marcinkiewicz-Zygmund families for `p = ∞` (p. 241). -/
theorem theorem5_sup (hm : ∀ n, Z.m n = n) : ¬ IsMZ ∞ Z := by sorry

end MZ
