/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.PlancherelPolya

/-!
# Change of the exponent (M10)

The second Marcinkiewicz-Zygmund inequality for polynomials of degree at most `κ n` and one exponent
gives it for degree `κ' n`, `κ' < κ`, and all exponents. Lemma 14.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p s : ℝ≥0∞} {Z : TriangularFamily}

/-- The second Marcinkiewicz-Zygmund inequality, for the polynomials of degree at most `κ n` in the
generation `n`, with the normalization `1 / (n + 1)`. -/
def RevIneq (Z : TriangularFamily) (p : ℝ≥0∞) (κ C : ℝ) : Prop :=
  ∀ (n : ℕ) (q : ℂ[X]), (q.natDegree : ℝ) ≤ κ * n →
    if p = ∞ then ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤ C * ⨆ j, ‖q.eval (Z.pt n j : ℂ)‖
    else circlePow p.toReal (q.eval ·) ≤
      C / (n + 1) * ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ p.toReal

/-- A separated family is a Marcinkiewicz-Zygmund family if and only if `m_n ≥ n` and the second
inequality holds for the degrees at most `n`. -/
theorem TriangularFamily.IsSeparated.isMZ_iff (hZ : Z.IsSeparated) (hp : 1 ≤ p) :
    IsMZ p Z ↔ (∀ n, n ≤ Z.m n) ∧ ∃ C, 0 < C ∧ RevIneq Z p 1 C := by sorry

/-- From `L^p` to `L^s`, losing a little in the degree. -/
theorem RevIneq.exists_of_lt (hZ : Z.IsSeparated) (hp : 1 ≤ p) (hs : 1 ≤ s) {κ κ' C : ℝ}
    (hC : 0 < C) (hκ' : 0 < κ') (hκ : κ' < κ) (h : RevIneq Z p κ C) :
    ∃ C', 0 < C' ∧ RevIneq Z s κ' C' := by sorry

/-- The family `𝒵'(n) = 𝒵([n t])`. -/
def TriangularFamily.rescale (Z : TriangularFamily) (t : ℝ) : TriangularFamily where
  m n := Z.m ⌊n * t⌋₊
  pt n := Z.pt ⌊n * t⌋₊

/-- **Lemma 14**, for all exponents: if `𝒵` is a separated Marcinkiewicz-Zygmund family for `L^p`,
then `𝒵'(n) = 𝒵([n(1 + δ)])` is one for `L^s`, `1 ≤ s ≤ ∞` (in the paper, `s = 2`). -/
theorem lemma14 (hZ : Z.IsSeparated) (hp : 1 ≤ p) (h : IsMZ p Z) {δ : ℝ} (hδ : 0 < δ)
    (hs : 1 ≤ s) : IsMZ s (Z.rescale (1 + δ)) := by sorry

end MZ
