/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Marcinkiewicz-Zygmund inequalities: definitions

All the definitions that appear in the main theorems of the formalization of

> J. Ortega-Cerdà, J. Saludes, *Marcinkiewicz-Zygmund inequalities*, J. Approx. Theory 145 (2007),
> 237-252.

This file imports only `Mathlib`. References `N-xx` are to `NOTEBOOK.md`.

## Conventions

* A generation `𝒵(n) = {z_{n,0}, …, z_{n,m_n}}` is an indexed family of `m_n + 1` points
  of the unit circle, so repeated points are allowed and counted.
* The discrete norms are normalized by `1 / (m_n + 1)` instead of the printed `1 / m_n`, which has
  no meaning for `n = 0`, `m_0 = 0` (N-01). `isMZ_iff_isMZPrinted` shows that this changes nothing.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

/-! ## Triangular families and Marcinkiewicz-Zygmund inequalities -/

/-- A triangular family `𝒵 = {z_{n,j}}`, `n = 0, 1, …`, `j = 0, …, m_n`, of points of the unit
circle (p. 237). -/
structure TriangularFamily where
  /-- The generation `n` has `m n + 1` points. -/
  m : ℕ → ℕ
  /-- The points `z_{n,j}`. -/
  pt : (n : ℕ) → Fin (m n + 1) → Circle

/-- `∫₀^{2π} |f(e^{iθ})|^p dθ`, the `p`-th power of the norm of `f` in `L^p(𝕋)`. -/
def circlePow (p : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖f (Circle.exp θ)‖ ^ p

/-- `(m_n + 1)⁻¹ ∑_j |f(z_{n,j})|^p`, the `p`-th power of the discrete norm of `f` in the
generation `n`. -/
def discretePow (Z : TriangularFamily) (p : ℝ) (n : ℕ) (f : ℂ → ℂ) : ℝ :=
  (∑ j, ‖f (Z.pt n j)‖ ^ p) / (Z.m n + 1)

/-- Definition 1 with a given constant `C`: for every polynomial `q` of degree at most `n`,
`C⁻¹ ‖q | 𝒵(n)‖_p^p ≤ ‖q‖_p^p ≤ C ‖q | 𝒵(n)‖_p^p` if `p < ∞`, and
`sup_𝕋 |q| ≤ C max_j |q(z_{n,j})|` if `p = ∞`. -/
def IsMZWith (p : ℝ≥0∞) (C : ℝ) (Z : TriangularFamily) : Prop :=
  ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n →
    if p = ∞ then ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤ C * ⨆ j, ‖q.eval (Z.pt n j : ℂ)‖
    else C⁻¹ * discretePow Z p.toReal n (q.eval ·) ≤ circlePow p.toReal (q.eval ·) ∧
      circlePow p.toReal (q.eval ·) ≤ C * discretePow Z p.toReal n (q.eval ·)

/-- **Definition 1.** `𝒵` is a Marcinkiewicz-Zygmund family for `L^p`, `1 ≤ p ≤ ∞`. -/
def IsMZ (p : ℝ≥0∞) (Z : TriangularFamily) : Prop :=
  ∃ C : ℝ, 0 < C ∧ IsMZWith p C Z

/-- Definition 1 for `p < ∞` with the printed normalization `1 / m_n`, for `n ≥ 1` (N-01). -/
def IsMZPrinted (p : ℝ) (Z : TriangularFamily) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (q : ℂ[X]), 1 ≤ n → q.natDegree ≤ n →
    C⁻¹ / Z.m n * ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ p ≤ circlePow p (q.eval ·) ∧
      circlePow p (q.eval ·) ≤ C / Z.m n * ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ p

/-- Inequality (7), the first of the two inequalities of Definition 1. -/
def IsPlancherelPolya (p : ℝ) (Z : TriangularFamily) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n →
    discretePow Z p n (q.eval ·) ≤ C * circlePow p (q.eval ·)

/-- `𝒵'` is a subfamily of `𝒵`: every generation of `𝒵'` consists of points of that of `𝒵`. -/
def TriangularFamily.IsSubfamily (Z' Z : TriangularFamily) : Prop :=
  ∀ n, range (Z'.pt n) ⊆ range (Z.pt n)

/-- **Definition 10.** `𝒵` is separated: `|z_{n,j} - z_{n,k}| ≥ ε / n` for `j ≠ k`. For `n = 0`
there is no condition (`ε / 0 = 0` in Lean). -/
def TriangularFamily.IsSeparated (Z : TriangularFamily) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (j k : Fin (Z.m n + 1)), j ≠ k →
    ε / n ≤ ‖(Z.pt n j : ℂ) - Z.pt n k‖

/-- The number of points of the generation `n` in the open arc `(x, x + L)` of the circle, that is,
the arc `{e^{it} : x < t < x + L}`. -/
def TriangularFamily.arcCount (Z : TriangularFamily) (n : ℕ) (x L : ℝ) : ℕ :=
  Nat.card {j : Fin (Z.m n + 1) // ∃ t ∈ Ioo x (x + L), Circle.exp t = Z.pt n j}

/-- Condition (6): the arcs of length `1 / n` contain at most `C m_n / n` points of `𝒵(n)`. -/
def TriangularFamily.HasBoundedCount (Z : TriangularFamily) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, (Z.arcCount n x (1 / n) : ℝ) * (n / (Z.m n + 1)) ≤ C

/-- The lower density `D⁻(𝒵) = liminf_{R → ∞} liminf_{n → ∞} min_x #(𝒵(n) ∩ (x, x + R/n)) / R` of
Theorems 13 and 15. -/
def TriangularFamily.lowerDensity (Z : TriangularFamily) : ℝ≥0∞ :=
  liminf (fun R : ℝ ↦ liminf (fun n : ℕ ↦
    (⨅ x ∈ Icc (0 : ℝ) (2 * π), (Z.arcCount n x (R / n) : ℝ≥0∞)) / ENNReal.ofReal R) atTop) atTop

/-- The family of the roots of unity: the generation `n` consists of the `M n + 1` roots of unity of
order `M n + 1`. -/
def rootsFamily (M : ℕ → ℕ) : TriangularFamily where
  m := M
  pt n j := Circle.exp (2 * π * j / (M n + 1))

/-! ## Trigonometric polynomials -/

/-- The family `𝒵'(n) = 𝒵([n t])`. -/
def TriangularFamily.rescale (Z : TriangularFamily) (t : ℝ) : TriangularFamily where
  m n := Z.m ⌊n * t⌋₊
  pt n := Z.pt ⌊n * t⌋₊

/-- `u` is a trigonometric (harmonic) polynomial of degree at most `n`: on the unit circle,
`u(z) = ∑_{|k| ≤ n} c_k z^k`. -/
def IsTrigPoly (n : ℕ) (u : Circle → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ z : Circle, u z = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * (z : ℂ) ^ k

/-! ## The Bernstein class and weak limits -/

/-- The Bernstein class: the entire functions of exponential type (at most) `π` that are bounded on
the real line. -/
structure MemBernstein (f : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ f
  exponentialType : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ z : ℂ, ‖f z‖ ≤ B * Real.exp ((π + ε) * ‖z‖)
  bounded : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M

/-- `Λ` is a uniqueness set for the class `A` of entire functions. -/
def IsUniquenessSet (A : Set (ℂ → ℂ)) (Λ : Set ℝ) : Prop :=
  ∀ f ∈ A, (∀ t ∈ Λ, f (t : ℂ) = 0) → f = 0

/-- The real sequence `Λ(n)` associated in (13) to the generation `n`: the `t` with
`e^{2πit/n} ∈ 𝒵(n)`. -/
def TriangularFamily.lift (Z : TriangularFamily) (n : ℕ) : Set ℝ :=
  {t | ∃ j, Circle.exp (2 * π * t / n) = Z.pt n j}

/-- **Definition 16.** The sets `Λ_k` converge weakly to `Λ`: for every closed interval `I`, the
Hausdorff distance of `(I ∩ Λ_k) ∪ ∂I` and `(I ∩ Λ) ∪ ∂I` tends to `0`. -/
def WeaklyConverges (S : ℕ → Set ℝ) (Λ : Set ℝ) : Prop :=
  ∀ a b : ℝ, a < b →
    Tendsto (fun k ↦ hausdorffDist (Icc a b ∩ S k ∪ {a, b}) (Icc a b ∩ Λ ∪ {a, b})) atTop (𝓝 0)

/-- **Definition 17**, corrected (N-12): `Λ ∈ W(𝒵)` if `Λ` is the weak limit of translates
`Λ(n_k) - τ_k` along a *subsequence* `n_k`. In the paper `n_k = k`; then `W(𝒵)` can be empty. -/
def TriangularFamily.IsWeakLimit (Z : TriangularFamily) (Λ : Set ℝ) : Prop :=
  ∃ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ ∧
    WeaklyConverges (fun k ↦ (fun t ↦ t - τ k) '' Z.lift (φ k)) Λ

/-- **Definition 18**, as printed: the closure, for the uniform norm on `ℝ`, of the linear
combinations of the exponentials `e^{irz}` with `r ∈ ℚ ∩ [-π, π]`, in the Bernstein class. -/
def printedF : Set (ℂ → ℂ) :=
  {f | MemBernstein f ∧ ∀ ε : ℝ, 0 < ε → ∃ (s : Finset ℚ) (a : ℚ → ℂ), (∀ r ∈ s, |(r : ℝ)| ≤ π) ∧
    ∀ x : ℝ, ‖f x - ∑ r ∈ s, a r * Complex.exp (Complex.I * r * x)‖ ≤ ε}

end MZ
