/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic
public import TauCeti.Analysis.Complex.Conformal.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# M. Riesz's theorem on partial sums (M07)

The partial sums of the Fourier series are uniformly bounded in `L^p(𝕋)`, `1 < p < ∞`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ}

/-- The Fourier coefficient `(2π)⁻¹ ∫₀^{2π} g(e^{iθ}) e^{-ikθ} dθ`. -/
def circleCoeff (g : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, g (Circle.exp θ) * Complex.exp (-(k * θ * Complex.I))

/-- The analytic partial sum `∑_{k=0}^n ĝ(k) z^k`. -/
def partialSum (n : ℕ) (g : ℂ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (circleCoeff g k)

open Laplacian in
/-- The submean property of a `C²` function with nonnegative Laplacian. -/
private theorem le_circleAverage_of_laplacian_nonneg {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (h : ∀ x, 0 ≤ Δ u x) :
    u 0 ≤ Real.circleAverage u 0 1 := by
  obtain ⟨v, hv, hvc, hve⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := (0 : ℂ)) (r := 1)
      (g := u) hu.continuous.continuousOn
  have h1 := (hu.contDiffOn.subharmonicOn_of_laplacian_nonneg isOpen_ball
    (fun x _ ↦ h x)).le_of_le_sphere (c := (0 : ℂ)) (r := 1) hu.continuous.continuousOn hv hvc
    (fun x hx ↦ (hve hx).ge) 0 (by simp)
  refine h1.trans_eq ?_
  have h2 : InnerProductSpace.HarmonicContOnCl v (ball (0 : ℂ) |1|) := by
    rw [abs_one]
    exact ⟨hv, by rwa [closure_ball _ one_ne_zero]⟩
  rw [← h2.circleAverage_eq]
  exact Real.circleAverage_congr_sphere (by simpa using hve)

open Laplacian in
/-- The composition with a polynomial keeps the sign of the Laplacian. -/
private theorem laplacian_comp_eval_nonneg {G : ℂ → ℝ} (hG : ContDiff ℝ 2 G)
    (h : ∀ x, 0 ≤ Δ G x) (F : ℂ[X]) (x : ℂ) :
    0 ≤ Δ (G ∘ fun z ↦ F.eval z) x := by
  rw [TauCeti.laplacian_comp_eq_norm_deriv_sq_smul hG.contDiffAt
    (F.differentiable.contDiff).contDiffAt]
  exact smul_nonneg (by positivity) (h _)

open Laplacian InnerProductSpace in
/-- The Laplacian of `(q + ε) ^ s`. -/
private theorem laplacian_add_const_rpow {q : ℂ → ℝ} (hq : ContDiff ℝ 2 q) (hq0 : ∀ w, 0 ≤ q w)
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) (w : ℂ) :
    ContDiff ℝ 2 (fun z ↦ (q z + ε) ^ s) ∧
    Δ (fun z ↦ (q z + ε) ^ s) w =
      s * (s - 1) * (q w + ε) ^ (s - 2) * ‖gradient q w‖ ^ 2 + s * (q w + ε) ^ (s - 1) * Δ q w := by
  have hp (w) : 0 < q w + ε := by linarith [hq0 w]
  refine ⟨(hq.add contDiff_const).rpow_const_of_ne fun z ↦ (hp z).ne', ?_⟩
  have hF : ContDiffAt ℝ 2 (fun t : ℝ ↦ (t + ε) ^ s) (q w) :=
    (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne (hp w).ne'
  have d1 (s' t : ℝ) (ht : 0 < t + ε) :
      HasDerivAt (fun t : ℝ ↦ (t + ε) ^ s') (s' * (t + ε) ^ (s' - 1)) t := by
    simpa using ((hasDerivAt_id t).add_const ε).rpow_const (p := s') (Or.inl ht.ne')
  have e1 : deriv (fun t : ℝ ↦ (t + ε) ^ s) =ᶠ[nhds (q w)] fun t ↦ s * (t + ε) ^ (s - 1) := by
    filter_upwards [lt_mem_nhds (show -ε < q w by linarith [hp w])] with t ht
    exact (d1 s t (by linarith)).deriv
  have := ContDiffAt.laplacian_comp hF hq.contDiffAt
  rw [Function.comp_def] at this
  rw [this, e1.deriv_eq, e1.self_of_nhds, ((d1 (s - 1) _ (hp w)).const_mul s).deriv]
  rw [show s - 1 - 1 = s - 2 by ring]; ring

/-- A holomorphic polynomial is controlled by its real part, `1 < p ≤ 2`. -/
theorem circlePow_le_circlePow_re (hp : 1 < p) (hp2 : p ≤ 2) (F : ℂ[X]) (hF : (F.eval 0).im = 0) :
    circlePow p (F.eval ·) ≤
      2 / (p - 1) * circlePow p (fun z ↦ ((F.eval z).re : ℂ)) := by sorry

/-- **M. Riesz's theorem**: `‖∑_{k=0}^n ĝ(k) z^k‖_p ≤ C_p ‖g‖_p`, uniformly in `n`, `1 < p < ∞`. -/
theorem exists_circlePow_partialSum_le (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : ℂ → ℂ), ContinuousOn g (sphere 0 1) →
      circlePow p ((partialSum n g).eval ·) ≤ C * circlePow p g := by sorry

end MZ
