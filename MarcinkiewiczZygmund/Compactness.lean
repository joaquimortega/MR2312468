/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.JensenUniqueness
public import MarcinkiewiczZygmund.Localization
public import MarcinkiewiczZygmund.Transfer
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Compactness (M14)

If all the weak limits are uniqueness sets, the second inequality holds for `p = ∞` and for degrees
slightly larger than `n`. A family of density larger than `1 / 2π` has this property.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {Z : TriangularFamily}

/-- The compactness argument of Beurling. The conclusion is for degrees up to `κ n` with `κ > 1`. -/
theorem exists_revIneq_of_forall_isUniquenessSet (hZ : Z.IsSeparated) (hm : ∀ n, n ≤ Z.m n)
    (h : ∀ Λ, Z.IsWeakLimit Λ → IsUniquenessSet {f | MemBernstein f} Λ) :
    ∃ κ C : ℝ, 1 < κ ∧ 0 < C ∧ RevIneq Z ∞ κ C := by sorry

/-- If `D⁻(𝒵) > 1 / 2π`, the weak limits of `𝒵` are uniqueness sets for the Bernstein class. -/
theorem isUniquenessSet_of_lt_lowerDensity (hZ : Z.IsSeparated)
    (hD : ENNReal.ofReal (1 / (2 * π)) < Z.lowerDensity) {Λ : Set ℝ} (hΛ : Z.IsWeakLimit Λ) :
    IsUniquenessSet {f | MemBernstein f} Λ := by sorry

end MZ
