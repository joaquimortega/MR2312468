/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.JensenFormula

/-!
# Zeros of functions of exponential type (M14a)

Jensen's formula: a nonzero function of exponential type `π t`, bounded on `ℝ`, cannot vanish on a
sequence at bounded distance from the lattice `ℤ / D`, `D > t`.

Adapted from `DensitiesHarmonicMeasure/{Holomorphic,Bernstein}.lean` of the formalization of
J. Ortega-Cerdà, *Densities and harmonic measure* (MR2277823, commit `0331df1a`, Apache-2.0).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

theorem eq_zero_of_forall_perturbed_lattice {t D L M : ℝ} {f : ℂ → ℂ} (ht : 0 ≤ t) (htD : t < D)
    (hf : Differentiable ℂ f) (hM : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (π * t * |z.im|))
    {γ : ℤ → ℝ} (hinj : Function.Injective γ) (hγ : ∀ k, |γ k - k / D| ≤ L)
    (h0 : ∀ k, f (γ k) = 0) : f = 0 := by sorry

end MZ
