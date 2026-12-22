/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Defs

/-!
# Integrals over the circle, arcs, and an auxiliary polynomial (M01)

Rotations, comparison of arcs and chords, the number of points of a family in an arc, uniqueness in
one generation, and the polynomial `a`, of degree at most `K`, with `a(1) = 1` and
`∫ |a|^p ≤ 4π / (K + 1)`, that localizes the inequalities.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ} {Z : TriangularFamily}

/-! ## Integrals over the circle -/

theorem circlePow_nonneg (p : ℝ) (f : ℂ → ℂ) : 0 ≤ circlePow p f := by sorry

/-- The integrals over the circle are invariant under rotations. -/
theorem circlePow_mul_left (p : ℝ) (f : ℂ → ℂ) (w : Circle) :
    circlePow p (fun z ↦ f (w * z)) = circlePow p f := by sorry

/-- The integrals over the circle are invariant under `z ↦ u / z`. -/
theorem circlePow_mul_inv (p : ℝ) (f : ℂ → ℂ) (u : Circle) :
    circlePow p (fun z ↦ f (u * z⁻¹)) = circlePow p f := by sorry

theorem intervalIntegrable_norm_eval_rpow (hp : 0 ≤ p) (q : ℂ[X]) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ ‖q.eval (Circle.exp θ : ℂ)‖ ^ p) volume a b := by sorry

theorem circlePow_eval_pos (hp : 0 < p) {q : ℂ[X]} (hq : q ≠ 0) :
    0 < circlePow p (q.eval ·) := by sorry

/-! ## Arcs and chords -/

theorem norm_circleExp_sub_le (s t : ℝ) :
    ‖(Circle.exp s : ℂ) - Circle.exp t‖ ≤ |s - t| := by sorry

theorem abs_le_norm_circleExp_sub_one {t : ℝ} (ht : |t| ≤ π) :
    2 / π * |t| ≤ ‖(Circle.exp t : ℂ) - 1‖ := by sorry

theorem exists_eq_mul_circleExp (z w : Circle) :
    ∃ t : ℝ, |t| ≤ π ∧ z = w * Circle.exp t := by sorry

/-! ## Points in an arc -/

/-- The number of points of a finite family in the open arc `(x, x + L)`. -/
def arcCard {ι : Type} (z : ι → Circle) (x L : ℝ) : ℕ :=
  Nat.card {j : ι // ∃ t ∈ Ioo x (x + L), Circle.exp t = z j}

theorem arcCount_eq_arcCard (Z : TriangularFamily) (n : ℕ) (x L : ℝ) :
    Z.arcCount n x L = arcCard (Z.pt n) x L := by sorry

theorem arcCard_mono {ι : Type} [Finite ι] (z : ι → Circle) {x L x' L' : ℝ} (hx : x' ≤ x)
    (hL : x + L ≤ x' + L') : arcCard z x L ≤ arcCard z x' L' := by sorry

theorem arcCard_add_two_pi {ι : Type} (z : ι → Circle) (x L : ℝ) :
    arcCard z (x + 2 * π) L = arcCard z x L := by sorry

/-- An arc of length `L < N L'` is covered by `N` arcs of length `L'`. -/
theorem arcCard_le_mul {ι : Type} [Finite ι] {z : ι → Circle} {L L' A : ℝ} {N : ℕ}
    (hN : L < N * L') (hA : ∀ x, (arcCard z x L' : ℝ) ≤ A) (x : ℝ) :
    (arcCard z x L : ℝ) ≤ N * A := by sorry

theorem arcCard_le_of_separated {ι : Type} [Finite ι] {z : ι → Circle} {δ L : ℝ} (hδ : 0 < δ)
    (hz : ∀ j k, j ≠ k → δ ≤ ‖(z j : ℂ) - z k‖) (hL : 0 ≤ L) (x : ℝ) :
    (arcCard z x L : ℝ) ≤ L / δ + 1 := by sorry

theorem card_le_of_separated {ι : Type} [Finite ι] {z : ι → Circle} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ j k, j ≠ k → δ ≤ ‖(z j : ℂ) - z k‖) : (Nat.card ι : ℝ) ≤ 2 * π / δ + 2 := by sorry

/-- A separated family satisfies `m_n ≤ C n` (p. 244). -/
theorem TriangularFamily.IsSeparated.exists_card_le (hZ : Z.IsSeparated) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (Z.m n + 1 : ℝ) ≤ C * (n + 1) := by sorry

/-- A separated family has a bounded number of points in the arcs of length `1 / n`. -/
theorem TriangularFamily.IsSeparated.exists_arcCount_le (hZ : Z.IsSeparated) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, (Z.arcCount n x (1 / n) : ℝ) ≤ A := by sorry

/-! ## Three facts used in several modules -/

/-- The mean of `z ^ k` over the circle. -/
theorem integral_circleExp_zpow (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, (Circle.exp θ : ℂ) ^ k = if k = 0 then 2 * π else 0 := by sorry

/-- Weierstrass' theorem for trigonometric polynomials. -/
theorem exists_isTrigPoly_norm_sub_le {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N : ℕ) (u : Circle → ℂ), IsTrigPoly N u ∧ ∀ z : Circle, ‖g z - u z‖ ≤ ε := by sorry

/-- At most `n` points are zeros of a nonzero polynomial of degree at most `n`. -/
theorem exists_ne_zero_natDegree_le_of_card_le {M n : ℕ} (z : Fin (M + 1) → Circle)
    (h : M + 1 ≤ n) :
    ∃ q : ℂ[X], q ≠ 0 ∧ q.natDegree ≤ n ∧ ∀ j, q.eval (z j : ℂ) = 0 := by sorry

/-! ## One generation -/

/-- At least `n + 1` different points control the polynomials of degree at most `n`. -/
theorem exists_forall_norm_eval_le_of_injective {M n : ℕ} {z : Fin (M + 1) → Circle}
    (hz : Function.Injective z) (hn : n ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℂ[X], q.natDegree ≤ n → ∀ w : Circle,
      ‖q.eval (w : ℂ)‖ ≤ C * ⨆ j, ‖q.eval (z j : ℂ)‖ := by sorry

/-- "Of course `m_n ≥ n`" (p. 238). -/
theorem IsMZ.le_m {p : ℝ≥0∞} (hp : 1 ≤ p) (h : IsMZ p Z) (n : ℕ) : n ≤ Z.m n := by sorry

/-- The points of a generation with `m_n = n` of a Marcinkiewicz-Zygmund family are different. -/
theorem IsMZ.injective_of_m_eq {p : ℝ≥0∞} (hp : 1 ≤ p) (h : IsMZ p Z) {n : ℕ} (hn : Z.m n = n) :
    Function.Injective (Z.pt n) := by sorry

/-- The normalization of the discrete norm by `1 / (m_n + 1)` is equivalent to the printed one. -/
theorem isMZ_iff_isMZPrinted (hp : 0 < p) :
    IsMZ (ENNReal.ofReal p) Z ↔ IsMZPrinted p Z := by sorry

/-! ## The auxiliary polynomial -/

/-- There is a polynomial `a` of degree at most `K`, bounded by `1` on the circle, with `a(1) = 1`,
`|a| ≥ 1/4` on the arc `|θ| ≤ 1 / K`, and `∫ |a|^p ≤ 4π / (K + 1)` for all `p ≥ 1`. -/
theorem exists_localizer (K : ℕ) :
    ∃ a : ℂ[X], a.natDegree ≤ K ∧ a.eval 1 = 1 ∧ (∀ z : Circle, ‖a.eval (z : ℂ)‖ ≤ 1) ∧
      (∀ θ : ℝ, |θ| * K ≤ 1 → 1 / 4 ≤ ‖a.eval (Circle.exp θ : ℂ)‖) ∧
      ∀ p : ℝ, 1 ≤ p → circlePow p (a.eval ·) ≤ 4 * π / (K + 1) := by sorry

end MZ
