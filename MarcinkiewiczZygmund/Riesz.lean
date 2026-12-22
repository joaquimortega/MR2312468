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

## Implementation notes

* `p ≤ 2`: the inequality `circlePow_le_circlePow_re` comes from the submean property of
  `((Re w)² + ε) ^ (p/2) - (p-1)/2 (|w|² + ε) ^ (p/2)` composed with `F`. The limit `ε → 0` only
  uses the subadditivity of `t ↦ t ^ (p/2)`.
* Instead of splitting a trigonometric polynomial into its real and imaginary parts, we write it
  as `z ^ (-m) Q(z)`, so that its analytic part is `Q /ₘ X ^ m`, and express the latter through two
  polynomials whose real parts are `Re` and `-Im` of `z ^ (-m) Q(z)` (`exists_re_eq`). The partial
  sum is the difference of two such analytic parts (`partialSum_eq_sub`).
* `p > 2`: duality, using that the partial sum operator is self-adjoint.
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

/-- The value of a partial sum. -/
theorem eval_partialSum (n : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    (partialSum n g).eval z = ∑ k ∈ Finset.range (n + 1), circleCoeff g k * z ^ k := by
  simp [partialSum, eval_finsetSum]

/-- The coefficients of a partial sum are the Fourier coefficients. -/
theorem coeff_partialSum (n : ℕ) (g : ℂ → ℂ) (k : ℕ) :
    (partialSum n g).coeff k = if k < n + 1 then circleCoeff g k else 0 := by
  rw [partialSum, finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]

/-- The partial sum of order `n` has degree at most `n`. -/
theorem natDegree_partialSum_le (n : ℕ) (g : ℂ → ℂ) : (partialSum n g).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk ↦
    (natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.1 hk)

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

open Laplacian InnerProductSpace in
/-- The Laplacian of `(Re w) ^ 2`, and the norm of its gradient. -/
private theorem laplacian_re_sq (w : ℂ) :
    ‖gradient (fun z : ℂ ↦ z.re ^ 2) w‖ ^ 2 = 4 * w.re ^ 2 ∧
      Δ (fun z : ℂ ↦ z.re ^ 2) w = 2 := by
  have d1 (z : ℂ) : HasFDerivAt (fun z : ℂ ↦ z.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    simpa using (Complex.reCLM.hasFDerivAt (x := z)).pow 2
  have d2 : HasFDerivAt (fun z : ℂ ↦ (2 * z.re) • Complex.reCLM)
      (((2 : ℝ) • Complex.reCLM).smulRight Complex.reCLM) w :=
    ((Complex.reCLM.hasFDerivAt (x := w)).const_mul 2).smul_const Complex.reCLM
  constructor
  · rw [gradient, LinearIsometryEquiv.norm_map, (d1 w).fderiv, norm_smul, Complex.reCLM_norm,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  · have e : fderiv ℝ (fun z : ℂ ↦ z.re ^ 2) = fun z ↦ (2 * z.re) • Complex.reCLM :=
      funext fun z ↦ (d1 z).fderiv
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_two_apply, e, d2.fderiv]

open Laplacian in
/-- The norm of the gradient and the Laplacian of `‖w‖ ^ 2`. -/
private theorem laplacian_norm_sq_complex (w : ℂ) :
    ‖gradient (fun z : ℂ ↦ ‖z‖ ^ 2) w‖ ^ 2 = 4 * ‖w‖ ^ 2 ∧
      Δ (fun z : ℂ ↦ ‖z‖ ^ 2) w = 4 := by
  constructor
  · rw [gradient, LinearIsometryEquiv.norm_map, fderiv_norm_sq_apply,
      ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm]
    norm_num
    ring
  · rw [TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]
    norm_num

open Laplacian in
/-- `(‖w‖ ^ 2 + ε) ^ s`, `s > 0`, is subharmonic. -/
private theorem laplacian_norm_sq_rpow_nonneg {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (w : ℂ) :
    0 ≤ Δ (fun z : ℂ ↦ (‖z‖ ^ 2 + ε) ^ s) w := by
  have h := (laplacian_add_const_rpow (q := fun z : ℂ ↦ ‖z‖ ^ 2) (contDiff_norm_sq ℝ)
    (fun z ↦ sq_nonneg _) hε s w).2
  obtain ⟨hg, hl⟩ := laplacian_norm_sq_complex w
  rw [h, hg, hl]
  have h0 : 0 < ‖w‖ ^ 2 + ε := by positivity
  have e : (‖w‖ ^ 2 + ε) ^ (s - 1) = (‖w‖ ^ 2 + ε) ^ (s - 2) * (‖w‖ ^ 2 + ε) := by
    rw [← Real.rpow_add_one h0.ne']; ring_nf
  rw [e]
  have : 0 ≤ s * (‖w‖ ^ 2 + ε) ^ (s - 2) * (4 * (s * ‖w‖ ^ 2 + ε)) := by positivity
  linear_combination this

open Laplacian in
/-- The function `G` of the proof of Riesz's theorem has a nonnegative Laplacian. -/
private theorem exists_rieszAux (hp : 1 < p) (hp2 : p ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (fun w : ℂ ↦ (w.re ^ 2 + ε) ^ (p / 2) - (p - 1) / 2 * (‖w‖ ^ 2 + ε) ^ (p / 2)) ∧
      ∀ w, 0 ≤ Δ
        (fun w : ℂ ↦ ((w.re ^ 2 + ε) ^ (p / 2) - (p - 1) / 2 * (‖w‖ ^ 2 + ε) ^ (p / 2) : ℝ))
        w := by
  have hre : ContDiff ℝ 2 (fun z : ℂ ↦ z.re ^ 2) := Complex.reCLM.contDiff.pow 2
  have h1 := fun w ↦ laplacian_add_const_rpow hre (fun z ↦ sq_nonneg _) hε (p / 2) w
  have h2 := fun w ↦ laplacian_add_const_rpow (q := fun z : ℂ ↦ ‖z‖ ^ 2) (contDiff_norm_sq ℝ)
    (fun z ↦ sq_nonneg _) hε (p / 2) w
  have c1 := (h1 0).1
  have c2 := (h2 0).1
  refine ⟨c1.sub (contDiff_const.mul c2), fun w ↦ ?_⟩
  have e : (fun w : ℂ ↦ (w.re ^ 2 + ε) ^ (p / 2) - (p - 1) / 2 * (‖w‖ ^ 2 + ε) ^ (p / 2)) =
      (fun w : ℂ ↦ (w.re ^ 2 + ε) ^ (p / 2)) -
        ((p - 1) / 2) • fun w : ℂ ↦ (‖w‖ ^ 2 + ε) ^ (p / 2) := by
    ext z; simp
  have c3 : ContDiffAt ℝ 2 (((p - 1) / 2) • fun w : ℂ ↦ (‖w‖ ^ 2 + ε) ^ (p / 2)) w :=
    ContDiffAt.const_smul ((p - 1) / 2) c2.contDiffAt
  rw [e, (c1.contDiffAt).laplacian_sub c3,
    InnerProductSpace.laplacian_smul _ c2.contDiffAt, smul_eq_mul, (h1 w).2, (h2 w).2,
    (laplacian_re_sq w).1, (laplacian_re_sq w).2, (laplacian_norm_sq_complex w).1,
    (laplacian_norm_sq_complex w).2]
  have hx : 0 < w.re ^ 2 + ε := by positivity
  have hr : 0 < ‖w‖ ^ 2 + ε := by positivity
  have hxr : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hmono : (‖w‖ ^ 2 + ε) ^ (p / 2 - 1) ≤ (w.re ^ 2 + ε) ^ (p / 2 - 1) :=
    Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)
  have ex : (w.re ^ 2 + ε) ^ (p / 2 - 1) = (w.re ^ 2 + ε) ^ (p / 2 - 2) * (w.re ^ 2 + ε) := by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  have er : (‖w‖ ^ 2 + ε) ^ (p / 2 - 1) = (‖w‖ ^ 2 + ε) ^ (p / 2 - 2) * (‖w‖ ^ 2 + ε) := by
    rw [← Real.rpow_add_one hr.ne']; ring_nf
  have A : p * (p - 1) * (w.re ^ 2 + ε) ^ (p / 2 - 1) ≤
      p / 2 * (p / 2 - 1) * (w.re ^ 2 + ε) ^ (p / 2 - 2) * (4 * w.re ^ 2) +
        p / 2 * (w.re ^ 2 + ε) ^ (p / 2 - 1) * 2 := by
    rw [ex]
    have : 0 ≤ p * (2 - p) * (w.re ^ 2 + ε) ^ (p / 2 - 2) * ε :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (Real.rpow_nonneg hx.le _)) hε.le
    linear_combination this
  have B : p / 2 * (p / 2 - 1) * (‖w‖ ^ 2 + ε) ^ (p / 2 - 2) * (4 * ‖w‖ ^ 2) +
      p / 2 * (‖w‖ ^ 2 + ε) ^ (p / 2 - 1) * 4 ≤ 2 * p * (‖w‖ ^ 2 + ε) ^ (p / 2 - 1) := by
    rw [er]
    have : 0 ≤ p * (2 - p) * (‖w‖ ^ 2 + ε) ^ (p / 2 - 2) * ‖w‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (Real.rpow_nonneg hr.le _)) (sq_nonneg _)
    linear_combination this
  have C := mul_le_mul_of_nonneg_left B (show (0 : ℝ) ≤ (p - 1) / 2 by linarith)
  have D := mul_le_mul_of_nonneg_left hmono
    (show (0 : ℝ) ≤ p * (p - 1) by exact mul_nonneg (by linarith) (by linarith))
  rw [sub_nonneg]
  exact C.trans (le_trans (by linear_combination D) A)

open Laplacian in
/-- The submean inequality over the circle for `G ∘ F`, with `F` a polynomial. -/
private theorem two_pi_mul_le_integral_comp_eval {G : ℂ → ℝ} (hG : ContDiff ℝ 2 G)
    (h : ∀ x, 0 ≤ Δ G x) (F : ℂ[X]) :
    2 * π * G (F.eval 0) ≤ ∫ θ in (0 : ℝ)..2 * π, G (F.eval (Circle.exp θ : ℂ)) := by
  have hu : ContDiff ℝ 2 (G ∘ fun z ↦ F.eval z) :=
    hG.comp ((F.differentiable.contDiff (n := 2)).restrict_scalars ℝ)
  have := le_circleAverage_of_laplacian_nonneg hu (laplacian_comp_eval_nonneg hG h F)
  have e : (fun θ ↦ (G ∘ fun z ↦ F.eval z) (circleMap 0 1 θ)) =
      fun θ ↦ G (F.eval (Circle.exp θ : ℂ)) := by
    funext θ
    simp [circleMap_zero, Circle.coe_exp]
  rw [Real.circleAverage_def, e, smul_eq_mul, le_inv_mul_iff₀ Real.two_pi_pos] at this
  exact this

/-- A holomorphic polynomial is controlled by its real part, `1 < p ≤ 2`. -/
theorem circlePow_le_circlePow_re (hp : 1 < p) (hp2 : p ≤ 2) (F : ℂ[X]) (hF : (F.eval 0).im = 0) :
    circlePow p (F.eval ·) ≤
      2 / (p - 1) * circlePow p (fun z ↦ ((F.eval z).re : ℂ)) := by
  have hc : 0 < (p - 1) / 2 := by linarith
  have hp0 : 0 ≤ p / 2 := by linarith
  have hpow (a : ℝ) (ha : 0 ≤ a) : (a ^ 2) ^ (p / 2) = a ^ p := by
    rw [← Real.rpow_natCast_mul ha]; congr 1; push_cast; ring
  have hF' := continuous_eval_circleExp F
  have key (ε : ℝ) (hε : 0 < ε) : (p - 1) / 2 * circlePow p (F.eval ·) ≤
      circlePow p (fun z ↦ ((F.eval z).re : ℂ)) + 2 * π * ε ^ (p / 2) := by
    obtain ⟨hG, hΔ⟩ := exists_rieszAux hp hp2 hε
    have h := two_pi_mul_le_integral_comp_eval hG hΔ F
    have h0 : 0 ≤ ((F.eval 0).re ^ 2 + ε) ^ (p / 2) -
        (p - 1) / 2 * (‖F.eval 0‖ ^ 2 + ε) ^ (p / 2) := by
      have : ‖F.eval 0‖ ^ 2 = (F.eval 0).re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hF]; ring
      rw [this, sub_nonneg]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    have i1 : Continuous fun θ : ℝ ↦ ((F.eval (Circle.exp θ : ℂ)).re ^ 2 + ε) ^ (p / 2) :=
      (((Complex.continuous_re.comp hF').pow 2).add continuous_const).rpow_const
        fun _ ↦ Or.inr hp0
    have i2 : Continuous fun θ : ℝ ↦ (‖F.eval (Circle.exp θ : ℂ)‖ ^ 2 + ε) ^ (p / 2) :=
      ((hF'.norm.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr hp0
    have h' := (mul_nonneg Real.two_pi_pos.le h0).trans h
    rw [intervalIntegral.integral_sub (i1.intervalIntegrable _ _)
      ((i2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      sub_nonneg] at h'
    have l1 : circlePow p (F.eval ·) ≤
        ∫ θ in (0 : ℝ)..2 * π, (‖F.eval (Circle.exp θ : ℂ)‖ ^ 2 + ε) ^ (p / 2) := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (intervalIntegrable_norm_eval_rpow (by linarith) F _ _) (i2.intervalIntegrable _ _)
        fun θ _ ↦ ?_
      rw [← hpow _ (norm_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hp0
    have ire : Continuous fun θ : ℝ ↦ ‖(((F.eval (Circle.exp θ : ℂ)).re : ℝ) : ℂ)‖ ^ p :=
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hF')).norm.rpow_const
        fun _ ↦ Or.inr (by linarith)
    have l2 : ∫ θ in (0 : ℝ)..2 * π, ((F.eval (Circle.exp θ : ℂ)).re ^ 2 + ε) ^ (p / 2) ≤
        circlePow p (fun z ↦ ((F.eval z).re : ℂ)) + 2 * π * ε ^ (p / 2) := by
      have : 2 * π * ε ^ (p / 2) = ∫ _ in (0 : ℝ)..2 * π, ε ^ (p / 2) := by simp
      rw [this, circlePow, ← intervalIntegral.integral_add (ire.intervalIntegrable _ _)
        intervalIntegrable_const]
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (i1.intervalIntegrable _ _)
        ((ire.add continuous_const).intervalIntegrable _ _) fun θ _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, ← hpow _ (abs_nonneg _), sq_abs]
      exact Real.rpow_add_le_add_rpow (sq_nonneg _) hε.le hp0 (by linarith)
    exact (mul_le_mul_of_nonneg_left l1 hc.le).trans (h'.trans l2)
  have lim : Tendsto (fun ε : ℝ ↦ circlePow p (fun z ↦ ((F.eval z).re : ℂ)) +
      2 * π * ε ^ (p / 2)) (𝓝[>] 0) (𝓝 (circlePow p (fun z ↦ ((F.eval z).re : ℂ)))) := by
    have : Tendsto (fun ε : ℝ ↦ ε ^ (p / 2)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (p / 2) (Or.inr hp0)).tendsto
      rwa [Real.zero_rpow (by linarith : p / 2 ≠ 0)] at this
    simpa using ((this.const_mul (2 * π)).const_add
      (circlePow p (fun z ↦ ((F.eval z).re : ℂ)))).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto lim (eventually_nhdsWithin_of_forall key)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linear_combination 2 * h

open Laplacian in
/-- The value at `0` of a polynomial is bounded by its `L^p` norm on the circle. -/
private theorem two_pi_mul_norm_eval_zero_rpow_le (hp : 0 < p) (hp2 : p ≤ 2) (F : ℂ[X]) :
    2 * π * ‖F.eval 0‖ ^ p ≤ circlePow p (F.eval ·) := by
  have hp0 : 0 ≤ p / 2 := by linarith
  have hpow (a : ℝ) (ha : 0 ≤ a) : (a ^ 2) ^ (p / 2) = a ^ p := by
    rw [← Real.rpow_natCast_mul ha]; congr 1; push_cast; ring
  have hF' := continuous_eval_circleExp F
  have key (ε : ℝ) (hε : 0 < ε) :
      2 * π * ‖F.eval 0‖ ^ p ≤ circlePow p (F.eval ·) + 2 * π * ε ^ (p / 2) := by
    have hG : ContDiff ℝ 2 (fun z : ℂ ↦ (‖z‖ ^ 2 + ε) ^ (p / 2)) :=
      ((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun z ↦
        (show 0 < ‖z‖ ^ 2 + ε by positivity).ne'
    have h := two_pi_mul_le_integral_comp_eval hG
      (laplacian_norm_sq_rpow_nonneg hε (by linarith : 0 < p / 2)) F
    have l1 : ‖F.eval 0‖ ^ p ≤ (‖F.eval 0‖ ^ 2 + ε) ^ (p / 2) := by
      rw [← hpow _ (norm_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hp0
    refine (mul_le_mul_of_nonneg_left l1 Real.two_pi_pos.le).trans (h.trans ?_)
    have i1 := intervalIntegrable_norm_eval_rpow hp.le F 0 (2 * π)
    have i2 : Continuous fun θ : ℝ ↦ (‖F.eval (Circle.exp θ : ℂ)‖ ^ 2 + ε) ^ (p / 2) :=
      ((hF'.norm.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr hp0
    have : 2 * π * ε ^ (p / 2) = ∫ _ in (0 : ℝ)..2 * π, ε ^ (p / 2) := by simp
    rw [this, circlePow, ← intervalIntegral.integral_add i1 intervalIntegrable_const]
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (i2.intervalIntegrable _ _)
      (i1.add intervalIntegrable_const) fun θ _ ↦ ?_
    rw [← hpow _ (norm_nonneg _)]
    exact Real.rpow_add_le_add_rpow (sq_nonneg _) hε.le hp0 (by linarith)
  have lim : Tendsto (fun ε : ℝ ↦ circlePow p (F.eval ·) + 2 * π * ε ^ (p / 2)) (𝓝[>] 0)
      (𝓝 (circlePow p (F.eval ·))) := by
    have : Tendsto (fun ε : ℝ ↦ ε ^ (p / 2)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (p / 2) (Or.inr hp0)).tendsto
      rwa [Real.zero_rpow (by linarith : p / 2 ≠ 0)] at this
    simpa using ((this.const_mul (2 * π)).const_add
      (circlePow p (F.eval ·))).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall key)

/-- `((a + b + c + d) / 2) ^ p` is at most `2 ^ p` times the sum of the `p`-th powers. -/
private theorem rpow_half_sum_four_le (hp : 0 ≤ p) {x a b c d : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : x ≤ (a + b + c + d) / 2) :
    x ^ p ≤ 2 ^ p * (a ^ p + b ^ p + c ^ p + d ^ p) := by
  have h' : x ≤ 2 * max (max a b) (max c d) := by
    have h1 := le_max_left (max a b) (max c d)
    have h2 := le_max_right (max a b) (max c d)
    linarith [le_max_left a b, le_max_right a b, le_max_left c d, le_max_right c d]
  have hm : max (max a b) (max c d) ^ p ≤ a ^ p + b ^ p + c ^ p + d ^ p := by
    have ha' := Real.rpow_nonneg ha p
    have hb' := Real.rpow_nonneg hb p
    have hc' := Real.rpow_nonneg hc p
    have hd' := Real.rpow_nonneg hd p
    rcases max_choice (max a b) (max c d) with e | e <;> rw [e]
    · rcases max_choice a b with e' | e' <;> rw [e'] <;> linarith
    · rcases max_choice c d with e' | e' <;> rw [e'] <;> linarith
  have hm0 : 0 ≤ max (max a b) (max c d) := ha.trans ((le_max_left _ _).trans (le_max_left _ _))
  calc x ^ p ≤ (2 * max (max a b) (max c d)) ^ p := Real.rpow_le_rpow hx h' hp
    _ = 2 ^ p * max (max a b) (max c d) ^ p := Real.mul_rpow zero_le_two hm0
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- The analytic part of `z ^ (-m) Q(z)` is a combination of two holomorphic polynomials whose
real parts are the real and imaginary parts of `z ^ (-m) Q(z)`. -/
private theorem exists_re_eq (Q : ℂ[X]) (m : ℕ) :
    ∃ F F' : ℂ[X], (F.eval 0).im = 0 ∧ (F'.eval 0).im = 0 ∧
      (∀ z : Circle, |(F.eval (z : ℂ)).re| ≤ ‖Q.eval (z : ℂ)‖) ∧
      (∀ z : Circle, |(F'.eval (z : ℂ)).re| ≤ ‖Q.eval (z : ℂ)‖) ∧
      C 2 * (Q /ₘ X ^ m) = F - C Complex.I * F' + C (F.eval 0 - Complex.I * F'.eval 0) := by
  set A := Q /ₘ X ^ m
  set L := Q %ₘ X ^ m with hL
  set B : ℂ[X] := ∑ j ∈ Finset.range m, monomial (m - j) (starRingEnd ℂ (L.coeff j)) with hB
  set q := A.eval 0 with hq
  have hdec : L + X ^ m * A = Q := modByMonic_add_div Q _
  have hB0 : B.eval 0 = 0 := by
    rw [hB, eval_finsetSum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have : m - j ≠ 0 := by have := Finset.mem_range.1 hj; lia
    simp [this]
  -- on the circle, `B` is the conjugate of `z ^ (-m) L(z)`
  have hBz (z : Circle) : B.eval (z : ℂ) = starRingEnd ℂ (L.eval (z : ℂ) / (z : ℂ) ^ m) := by
    have hdeg : L.degree < m := by
      simpa [hL] using degree_modByMonic_lt Q (monic_X_pow (R := ℂ) m)
    have hLs : L.eval (z : ℂ) = ∑ j ∈ Finset.range m, L.coeff j * (z : ℂ) ^ j := by
      rcases eq_or_ne L 0 with h0 | h0
      · simp [h0]
      · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hdeg) _
    have hz : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
      rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rw [hB, eval_finsetSum, hLs, Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_range.1 hj).le
    rw [eval_monomial, map_div₀, map_mul, map_pow, map_pow, hz, inv_pow, inv_pow,
      div_inv_eq_mul, pow_sub₀ _ z.coe_ne_zero hj']
    ring
  have hQz (z : Circle) : Q.eval (z : ℂ) / (z : ℂ) ^ m =
      L.eval (z : ℂ) / (z : ℂ) ^ m + A.eval (z : ℂ) := by
    rw [← hdec, eval_add, eval_mul, eval_pow, eval_X, add_div,
      mul_div_cancel_left₀ _ (pow_ne_zero _ z.coe_ne_zero)]
  have hn (z : Circle) : ‖Q.eval (z : ℂ) / (z : ℂ) ^ m‖ = ‖Q.eval (z : ℂ)‖ := by
    simp
  set F := A + B - C (Complex.I * q.im) with hF
  set F' := C Complex.I * A - C Complex.I * B - C (Complex.I * q.re) with hF'
  have hF0 : F.eval 0 = q.re := by
    rw [hF, eval_sub, eval_add, eval_C, hB0, add_zero, ← hq]
    conv_lhs => enter [1]; rw [← Complex.re_add_im q]
    ring
  have hF'0 : F'.eval 0 = -q.im := by
    rw [hF', eval_sub, eval_sub, eval_mul, eval_mul, eval_C, eval_C, hB0, mul_zero, sub_zero,
      ← hq]
    conv_lhs => enter [1, 2]; rw [← Complex.re_add_im q]
    linear_combination (q.im : ℂ) * Complex.I_mul_I
  refine ⟨F, F', by simp [hF0], by simp [hF'0], fun z ↦ ?_, fun z ↦ ?_, ?_⟩
  · have : (F.eval (z : ℂ)).re = (Q.eval (z : ℂ) / (z : ℂ) ^ m).re := by
      rw [hQz, hF, eval_sub, eval_add, eval_C, hBz]
      generalize L.eval (z : ℂ) / (z : ℂ) ^ m = w
      simp [add_comm]
    rw [this, ← hn z]
    exact Complex.abs_re_le_norm _
  · have : (F'.eval (z : ℂ)).re = -(Q.eval (z : ℂ) / (z : ℂ) ^ m).im := by
      rw [hQz, hF', eval_sub, eval_sub, eval_mul, eval_mul, eval_C, eval_C, hBz]
      generalize L.eval (z : ℂ) / (z : ℂ) ^ m = w
      simp
      ring
    rw [this, abs_neg, ← hn z]
    exact Complex.abs_im_le_norm _
  · have e : F.eval 0 - Complex.I * F'.eval 0 = q := by
      rw [hF0, hF'0]
      conv_rhs => rw [← Complex.re_add_im q]
      ring
    have h1 : C Complex.I * C Complex.I = (-1 : ℂ[X]) := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have h2 : C q = C (q.re : ℂ) + C Complex.I * C (q.im : ℂ) := by
      rw [← map_mul, ← map_add, mul_comm, Complex.re_add_im]
    rw [e, hF, hF', map_ofNat, map_mul, map_mul, h2]
    linear_combination (A - B - C (q.re : ℂ)) * h1

/-- The analytic part of `z ^ (-m) Q(z)` is bounded in `L^p`, `1 < p ≤ 2`, uniformly in `m` and
`Q`. -/
private theorem exists_circlePow_divByMonic_le (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℂ[X]) (m : ℕ),
      circlePow p ((Q /ₘ X ^ m).eval ·) ≤ K * circlePow p (Q.eval ·) := by
  have hc : 0 < 2 / (p - 1) := div_pos two_pos (by linarith)
  have hp0 : 0 ≤ p := by linarith
  refine ⟨2 ^ p * (4 * (2 / (p - 1))), by positivity, fun Q m ↦ ?_⟩
  obtain ⟨F, F', hF, hF', hr, hr', he⟩ := exists_re_eq Q m
  have bound (G : ℂ[X]) (hG : (G.eval 0).im = 0)
      (hGr : ∀ z : Circle, |(G.eval (z : ℂ)).re| ≤ ‖Q.eval (z : ℂ)‖) :
      circlePow p (G.eval ·) ≤ 2 / (p - 1) * circlePow p (Q.eval ·) := by
    refine (circlePow_le_circlePow_re hp hp2 G hG).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    have ire : Continuous fun θ : ℝ ↦ ‖(((G.eval (Circle.exp θ : ℂ)).re : ℝ) : ℂ)‖ ^ p :=
      (Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp (continuous_eval_circleExp G))).norm.rpow_const
        fun _ ↦ Or.inr hp0
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (ire.intervalIntegrable _ _)
      (intervalIntegrable_norm_eval_rpow hp0 Q _ _) fun θ _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.rpow_le_rpow (abs_nonneg _) (hGr _) hp0
  have i1 := intervalIntegrable_norm_eval_rpow hp0 F 0 (2 * π)
  have i2 := intervalIntegrable_norm_eval_rpow hp0 F' 0 (2 * π)
  have main : circlePow p ((Q /ₘ X ^ m).eval ·) ≤ 2 ^ p * (circlePow p (F.eval ·) +
      circlePow p (F'.eval ·) + 2 * π * ‖F.eval 0‖ ^ p + 2 * π * ‖F'.eval 0‖ ^ p) := by
    have : 2 ^ p * (circlePow p (F.eval ·) + circlePow p (F'.eval ·) +
        2 * π * ‖F.eval 0‖ ^ p + 2 * π * ‖F'.eval 0‖ ^ p) =
        ∫ θ in (0 : ℝ)..2 * π, 2 ^ p * (‖F.eval (Circle.exp θ : ℂ)‖ ^ p +
          ‖F'.eval (Circle.exp θ : ℂ)‖ ^ p + ‖F.eval 0‖ ^ p + ‖F'.eval 0‖ ^ p) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          ((i1.add i2).add intervalIntegrable_const) intervalIntegrable_const,
        intervalIntegral.integral_add (i1.add i2) intervalIntegrable_const,
        intervalIntegral.integral_add i1 i2]
      simp [circlePow]
    rw [this]
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (intervalIntegrable_norm_eval_rpow hp0 _ _ _)
      ((((i1.add i2).add intervalIntegrable_const).add intervalIntegrable_const).const_mul _)
      fun θ _ ↦ ?_
    refine rpow_half_sum_four_le hp0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) ?_
    have h := congr_arg (fun P : ℂ[X] ↦ ‖P.eval (Circle.exp θ : ℂ)‖) he
    simp only [eval_mul, eval_add, eval_sub, eval_C, norm_mul, Complex.norm_two] at h
    have t1 := norm_add_le (F.eval (Circle.exp θ : ℂ) - Complex.I * F'.eval (Circle.exp θ : ℂ))
      (F.eval 0 - Complex.I * F'.eval 0)
    have t2 := norm_sub_le (F.eval (Circle.exp θ : ℂ)) (Complex.I * F'.eval (Circle.exp θ : ℂ))
    have t3 := norm_sub_le (F.eval 0) (Complex.I * F'.eval 0)
    rw [norm_mul, Complex.norm_I, one_mul] at t2 t3
    linarith
  have z1 := two_pi_mul_norm_eval_zero_rpow_le (by linarith) hp2 F
  have z2 := two_pi_mul_norm_eval_zero_rpow_le (by linarith) hp2 F'
  have b1 := bound F hF hr
  have b2 := bound F' hF' hr'
  refine main.trans ?_
  rw [mul_assoc (2 ^ p : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A function continuous on the circle, as a function of the angle. -/
private theorem continuous_comp_circleExp {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1)) :
    Continuous fun θ : ℝ ↦ g (Circle.exp θ) :=
  hg.comp_continuous (continuous_subtypeVal.comp Circle.exp.continuous) fun θ ↦ by simp

/-- The coefficients of the quotient by `X ^ m`. -/
private theorem coeff_divByMonic_X_pow (Q : ℂ[X]) (m k : ℕ) :
    (Q /ₘ X ^ m).coeff k = Q.coeff (k + m) := by
  nontriviality ℂ
  have h := congr_arg (fun P : ℂ[X] ↦ P.coeff (k + m)) (modByMonic_add_div Q (X ^ m : ℂ[X]))
  simp only [coeff_add, coeff_X_pow_mul] at h
  have h0 : (Q %ₘ X ^ m).coeff (k + m) = 0 := by
    refine coeff_eq_zero_of_degree_lt
      ((degree_modByMonic_lt Q (monic_X_pow (R := ℂ) m)).trans_le ?_)
    rw [degree_X_pow]
    exact_mod_cast Nat.le_add_left m k
  rwa [h0, zero_add] at h

/-- The Fourier coefficients of `e^{-imθ} Q(e^{iθ})`. -/
private theorem circleCoeff_eq_coeff {u : ℂ → ℂ} {Q : ℂ[X]} {m : ℕ}
    (hu : ∀ z : Circle, u z = Q.eval (z : ℂ) / (z : ℂ) ^ m) (k : ℕ) :
    circleCoeff u k = Q.coeff (k + m) := by
  have e (θ : ℝ) : u (Circle.exp θ) * Complex.exp (-(((k : ℤ) : ℂ) * θ * Complex.I)) =
      ∑ j ∈ Finset.range (Q.natDegree + 1),
        Q.coeff j * (Circle.exp θ : ℂ) ^ ((j : ℤ) - (k + m : ℕ)) := by
    have h1 : Complex.exp (-(((k : ℤ) : ℂ) * θ * Complex.I)) = ((Circle.exp θ : ℂ) ^ k)⁻¹ := by
      rw [Circle.coe_exp, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
      congr 1; push_cast; ring
    rw [hu, h1, eval_eq_sum_range, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zpow_sub₀ (Circle.exp θ).coe_ne_zero, zpow_natCast, zpow_natCast, pow_add,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hi (j : ℕ) : IntervalIntegrable (fun θ : ℝ ↦
      Q.coeff j * (Circle.exp θ : ℂ) ^ ((j : ℤ) - (k + m : ℕ))) volume 0 (2 * π) :=
    (continuous_const.mul ((continuous_subtypeVal.comp Circle.exp.continuous).zpow₀ _
      fun θ ↦ Or.inl (Circle.exp θ).coe_ne_zero)).intervalIntegrable _ _
  rw [circleCoeff]
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hi j]
  simp only [intervalIntegral.integral_const_mul, integral_circleExp_zpow, sub_eq_zero,
    Nat.cast_inj, apply_ite Complex.ofReal, Complex.ofReal_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    push_cast
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using h), mul_zero]

/-- A polynomial of degree at most `n` is its own partial sum. -/
theorem partialSum_eval_of_natDegree_le {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) :
    partialSum n (q.eval ·) = q := by
  ext k
  rw [coeff_partialSum,
    circleCoeff_eq_coeff (u := (q.eval ·)) (Q := q) (m := 0) (fun _ ↦ by simp), add_zero]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

/-- A trigonometric polynomial of degree at most `N` is `z ^ (-N) Q(z)` with `Q` a polynomial. -/
private theorem exists_polynomial_of_isTrigPoly {N : ℕ} {u : Circle → ℂ} (hu : IsTrigPoly N u) :
    ∃ Q : ℂ[X], ∀ z : Circle, u z = Q.eval (z : ℂ) / (z : ℂ) ^ N := by
  obtain ⟨c, hc⟩ := hu
  refine ⟨∑ j ∈ Finset.range (2 * N + 1), monomial j (c ((j : ℤ) - N)), fun z ↦ ?_⟩
  have himg : Finset.Icc (-(N : ℤ)) N =
      (Finset.range (2 * N + 1)).image fun j : ℕ ↦ (j : ℤ) - N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(k + N).toNat, by lia, by lia⟩
    · rintro ⟨j, hj, rfl⟩
      lia
  rw [hc, himg, Finset.sum_image fun a _ b _ h ↦ by lia, eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_monomial, zpow_sub₀ z.coe_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]

/-- `∫ ‖f‖ ^ p ≤ 2 ^ p (∫ ‖g‖ ^ p + ∫ ‖k‖ ^ p)` if `‖f‖ ≤ ‖g‖ + ‖k‖` on the circle. -/
private theorem circlePow_le_of_norm_le_add (hp : 0 ≤ p) {f g k : ℂ → ℂ}
    (hf : Continuous fun θ : ℝ ↦ f (Circle.exp θ))
    (hg : Continuous fun θ : ℝ ↦ g (Circle.exp θ))
    (hk : Continuous fun θ : ℝ ↦ k (Circle.exp θ))
    (h : ∀ z : Circle, ‖f z‖ ≤ ‖g z‖ + ‖k z‖) :
    circlePow p f ≤ 2 ^ p * (circlePow p g + circlePow p k) := by
  have i1 : Continuous fun θ : ℝ ↦ ‖f (Circle.exp θ)‖ ^ p :=
    hf.norm.rpow_const fun _ ↦ Or.inr hp
  have i2 : Continuous fun θ : ℝ ↦ ‖g (Circle.exp θ)‖ ^ p :=
    hg.norm.rpow_const fun _ ↦ Or.inr hp
  have i3 : Continuous fun θ : ℝ ↦ ‖k (Circle.exp θ)‖ ^ p :=
    hk.norm.rpow_const fun _ ↦ Or.inr hp
  have : 2 ^ p * (circlePow p g + circlePow p k) =
      ∫ θ in (0 : ℝ)..2 * π, 2 ^ p * (‖g (Circle.exp θ)‖ ^ p + ‖k (Circle.exp θ)‖ ^ p) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (i2.intervalIntegrable _ _) (i3.intervalIntegrable _ _)]
    rfl
  rw [this]
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (i1.intervalIntegrable _ _)
    (((i2.add i3).const_mul _).intervalIntegrable _ _) fun θ _ ↦ ?_
  set a := ‖g (Circle.exp θ)‖
  set b := ‖k (Circle.exp θ)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hm : max a b ^ p ≤ a ^ p + b ^ p := by
    have ha' := Real.rpow_nonneg ha p
    have hb' : 0 ≤ b ^ p := Real.rpow_nonneg (norm_nonneg _) p
    rcases max_choice a b with e | e <;> rw [e] <;> linarith
  have hx : ‖f (Circle.exp θ)‖ ≤ 2 * max a b :=
    (h _).trans (by linarith [le_max_left a b, le_max_right a b])
  calc ‖f (Circle.exp θ)‖ ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (norm_nonneg _) hx hp
    _ = 2 ^ p * max a b ^ p := Real.mul_rpow zero_le_two (ha.trans (le_max_left _ _))
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- The Fourier coefficients of uniformly close functions are close. -/
private theorem norm_circleCoeff_sub_le {g h : ℂ → ℂ}
    (hg : Continuous fun θ : ℝ ↦ g (Circle.exp θ))
    (hh : Continuous fun θ : ℝ ↦ h (Circle.exp θ)) {ε : ℝ} (hgh : ∀ z : Circle, ‖g z - h z‖ ≤ ε)
    (k : ℤ) : ‖circleCoeff g k - circleCoeff h k‖ ≤ ε := by
  have he : Continuous fun θ : ℝ ↦ Complex.exp (-(k * θ * Complex.I)) := by fun_prop
  have i1 := (hg.mul he).intervalIntegrable (μ := volume) 0 (2 * π)
  have i2 := (hh.mul he).intervalIntegrable (μ := volume) 0 (2 * π)
  simp only [Pi.mul_def] at i1 i2
  have bound : ‖∫ θ in (0 : ℝ)..2 * π, (g (Circle.exp θ) * Complex.exp (-(k * θ * Complex.I)) -
      h (Circle.exp θ) * Complex.exp (-(k * θ * Complex.I)))‖ ≤ ε * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    have : ‖Complex.exp (-(k * θ * Complex.I))‖ = 1 := by
      rw [show -(k * θ * Complex.I) = ((-(k * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [← sub_mul, norm_mul, this, mul_one]
    exact hgh _
  rw [circleCoeff, circleCoeff, ← mul_sub, ← intervalIntegral.integral_sub i1 i2, norm_mul]
  have e : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    simp [abs_of_pos Real.pi_pos]
  rw [e, inv_mul_le_iff₀ Real.two_pi_pos]
  refine bound.trans_eq ?_
  rw [sub_zero, abs_of_pos Real.two_pi_pos, mul_comm]

/-- The partial sums of `z ^ (-N) Q(z)` in terms of the analytic parts of shifts of `Q`. -/
private theorem partialSum_eq_sub {u : ℂ → ℂ} {Q : ℂ[X]} {N : ℕ}
    (hu : ∀ z : Circle, u z = Q.eval (z : ℂ) / (z : ℂ) ^ N) (n : ℕ) :
    partialSum n u = Q /ₘ X ^ N - X ^ (n + 1) * (Q /ₘ X ^ (N + n + 1)) := by
  ext k
  rw [coeff_partialSum, circleCoeff_eq_coeff hu, coeff_sub, coeff_X_pow_mul',
    coeff_divByMonic_X_pow, coeff_divByMonic_X_pow]
  by_cases h : k < n + 1
  · rw [ite_eq_left h, ite_eq_right (by lia), sub_zero]
  · rw [ite_eq_right h, ite_eq_left (by lia),
      show k - (n + 1) + (N + n + 1) = k + N by lia, sub_self]

/-- Riesz's theorem for `1 < p ≤ 2`. -/
private theorem exists_circlePow_partialSum_le_of_le_two (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : ℂ → ℂ), ContinuousOn g (sphere 0 1) →
      circlePow p ((partialSum n g).eval ·) ≤ C * circlePow p g := by
  obtain ⟨K, hK, hKQ⟩ := exists_circlePow_divByMonic_le hp hp2
  have hp0 : 0 ≤ p := by linarith
  refine ⟨2 ^ p * (2 ^ p * (2 * K * 2 ^ p)), by positivity, fun n g hg ↦ ?_⟩
  have hgc := continuous_comp_circleExp hg
  have key (ε : ℝ) (hε : 0 < ε) : circlePow p ((partialSum n g).eval ·) ≤
      2 ^ p * (2 ^ p * (2 * K * (2 ^ p * (circlePow p g + 2 * π * ε ^ p))) +
        2 * π * ((n + 1) * ε) ^ p) := by
    obtain ⟨N, u, hu, hgu⟩ := exists_isTrigPoly_norm_sub_le hg hε
    obtain ⟨Q, hQ⟩ := exists_polynomial_of_isTrigPoly hu
    set U : ℂ → ℂ := fun z ↦ Q.eval z / z ^ N
    have hUu (z : Circle) : u z = U z := hQ z
    have hUc : Continuous fun θ : ℝ ↦ U (Circle.exp θ) :=
      (continuous_eval_circleExp Q).div
        ((continuous_subtypeVal.comp Circle.exp.continuous).pow N)
        fun θ ↦ pow_ne_zero _ (Circle.exp θ).coe_ne_zero
    have hQg : circlePow p (Q.eval ·) ≤ 2 ^ p * (circlePow p g + 2 * π * ε ^ p) := by
      have e0 : circlePow p (fun _ ↦ (ε : ℂ)) = 2 * π * ε ^ p := by
        rw [circlePow_const, Complex.norm_real, Real.norm_of_nonneg hε.le]
      rw [← e0]
      refine circlePow_le_of_norm_le_add hp0 (continuous_eval_circleExp Q) hgc
        continuous_const fun z ↦ ?_
      have e : ‖Q.eval (z : ℂ)‖ = ‖u z‖ := by simp [hQ]
      rw [e, Complex.norm_real, Real.norm_of_nonneg hε.le]
      have := norm_le_norm_add_norm_sub (g z) (u z)
      linarith [hgu z]
    have hSU : circlePow p ((partialSum n U).eval ·) ≤
        2 ^ p * (2 * K * (2 ^ p * (circlePow p g + 2 * π * ε ^ p))) := by
      have h := circlePow_le_of_norm_le_add hp0 (f := ((partialSum n U).eval ·))
        (g := ((Q /ₘ X ^ N).eval ·)) (k := ((Q /ₘ X ^ (N + n + 1)).eval ·))
        (continuous_eval_circleExp _) (continuous_eval_circleExp _) (continuous_eval_circleExp _)
        fun z ↦ by
          rw [partialSum_eq_sub (u := U) (fun _ ↦ rfl) n, eval_sub, eval_mul, eval_pow, eval_X]
          refine (norm_sub_le _ _).trans_eq ?_
          rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h1 := (hKQ Q N).trans (mul_le_mul_of_nonneg_left hQg hK.le)
      have h2 := (hKQ Q (N + n + 1)).trans (mul_le_mul_of_nonneg_left hQg hK.le)
      linarith
    have hδ : 0 ≤ ((n : ℝ) + 1) * ε := by positivity
    have h := circlePow_le_of_norm_le_add hp0 (f := ((partialSum n g).eval ·))
      (g := ((partialSum n U).eval ·)) (k := fun _ ↦ ((((n : ℝ) + 1) * ε : ℝ) : ℂ))
      (continuous_eval_circleExp _) (continuous_eval_circleExp _) continuous_const fun z ↦ by
        have hd : ‖(partialSum n g).eval (z : ℂ) - (partialSum n U).eval (z : ℂ)‖ ≤
            (n + 1) * ε := by
          rw [eval_partialSum, eval_partialSum, ← Finset.sum_sub_distrib]
          refine (norm_sum_le_of_le _ (n := fun _ ↦ ε) fun k _ ↦ ?_).trans_eq (by simp)
          rw [← sub_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
          exact norm_circleCoeff_sub_le hgc hUc (fun w ↦ hUu w ▸ hgu w) _
        rw [Complex.norm_real, Real.norm_of_nonneg hδ]
        have := norm_le_norm_add_norm_sub' ((partialSum n g).eval (z : ℂ))
          ((partialSum n U).eval (z : ℂ))
        linarith
    rw [circlePow_const, Complex.norm_real, Real.norm_of_nonneg hδ] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hSU le_rfl) (by positivity))
  have lim : Tendsto (fun ε : ℝ ↦
      2 ^ p * (2 ^ p * (2 * K * (2 ^ p * (circlePow p g + 2 * π * ε ^ p))) +
        2 * π * ((n + 1) * ε) ^ p)) (𝓝[>] 0)
      (𝓝 (2 ^ p * (2 ^ p * (2 * K * 2 ^ p)) * circlePow p g)) := by
    have h0 : Continuous fun ε : ℝ ↦
        2 ^ p * (2 ^ p * (2 * K * (2 ^ p * (circlePow p g + 2 * π * ε ^ p))) +
          2 * π * ((n + 1) * ε) ^ p) := by
      have : Continuous fun ε : ℝ ↦ ε ^ p := Real.continuous_rpow_const hp0
      have : Continuous fun ε : ℝ ↦ ((n + 1) * ε) ^ p :=
        this.comp (continuous_const.mul continuous_id)
      fun_prop
    have := (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [mul_zero, Real.zero_rpow (by linarith : p ≠ 0)] at this
    convert this using 2
    ring
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall key)

/-- The pairing of a partial sum with `b`, in terms of the Fourier coefficients. -/
private theorem integral_partialSum_mul_conj (n : ℕ) (a : ℂ → ℂ) {b : ℂ → ℂ}
    (hb : Continuous fun θ : ℝ ↦ b (Circle.exp θ)) :
    ∫ θ in (0 : ℝ)..2 * π, (partialSum n a).eval (Circle.exp θ : ℂ) *
        starRingEnd ℂ (b (Circle.exp θ)) =
      2 * π * ∑ k ∈ Finset.range (n + 1), circleCoeff a k * starRingEnd ℂ (circleCoeff b k) := by
  have hi (k : ℕ) : IntervalIntegrable (fun θ : ℝ ↦ circleCoeff a k *
      ((Circle.exp θ : ℂ) ^ k * starRingEnd ℂ (b (Circle.exp θ)))) volume 0 (2 * π) :=
    (continuous_const.mul (((continuous_subtypeVal.comp Circle.exp.continuous).pow k).mul
      (Complex.continuous_conj.comp hb))).intervalIntegrable _ _
  have e (k : ℕ) : ∫ θ in (0 : ℝ)..2 * π,
      (Circle.exp θ : ℂ) ^ k * starRingEnd ℂ (b (Circle.exp θ)) =
        2 * π * starRingEnd ℂ (circleCoeff b k) := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [circleCoeff, map_mul, ← intervalIntegral.intervalIntegral_conj, map_inv₀, map_mul,
      map_ofNat, Complex.conj_ofReal, ← mul_assoc, mul_inv_cancel₀ (by simp [this]), one_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj, mul_comm, Circle.coe_exp, ← Complex.exp_natCast_mul]
    congr 2
    simp [mul_assoc]
  simp_rw [eval_partialSum, Finset.sum_mul, mul_assoc (circleCoeff a _)]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hi k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, e]
  ring

/-- The partial sum operator is self-adjoint. -/
theorem integral_partialSum_mul_conj_comm (n : ℕ) {a b : ℂ → ℂ}
    (ha : Continuous fun θ : ℝ ↦ a (Circle.exp θ))
    (hb : Continuous fun θ : ℝ ↦ b (Circle.exp θ)) :
    ∫ θ in (0 : ℝ)..2 * π, (partialSum n a).eval (Circle.exp θ : ℂ) *
        starRingEnd ℂ (b (Circle.exp θ)) =
      ∫ θ in (0 : ℝ)..2 * π, a (Circle.exp θ) *
        starRingEnd ℂ ((partialSum n b).eval (Circle.exp θ : ℂ)) := by
  have e : ∫ θ in (0 : ℝ)..2 * π, a (Circle.exp θ) *
      starRingEnd ℂ ((partialSum n b).eval (Circle.exp θ : ℂ)) =
      starRingEnd ℂ (∫ θ in (0 : ℝ)..2 * π, (partialSum n b).eval (Circle.exp θ : ℂ) *
        starRingEnd ℂ (a (Circle.exp θ))) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [mul_comm]
  rw [e, integral_partialSum_mul_conj n a hb, integral_partialSum_mul_conj n b ha, map_mul,
    map_mul, map_ofNat, Complex.conj_ofReal, map_sum]
  simp [mul_comm]

/-- Hölder's inequality on the circle. -/
private theorem integral_norm_mul_norm_le {q : ℝ} (hpq : p.HolderConjugate q) {f g : ℂ → ℂ}
    (hf : Continuous fun θ : ℝ ↦ f (Circle.exp θ))
    (hg : Continuous fun θ : ℝ ↦ g (Circle.exp θ)) :
    ∫ θ in (0 : ℝ)..2 * π, ‖f (Circle.exp θ)‖ * ‖g (Circle.exp θ)‖ ≤
      circlePow p f ^ (1 / p) * circlePow q g ^ (1 / q) := by
  have mem (r : ℝ) (u : ℝ → ℝ) (hu : Continuous u) :
      MemLp u (ENNReal.ofReal r) (volume.restrict (Ioc 0 (2 * π))) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      hu.continuousOn
    refine MemLp.of_bound hu.aestronglyMeasurable M ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hM x (Ioc_subset_Icc_self hx)
  simp only [circlePow, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun _ ↦ norm_nonneg _)
    (ae_of_all _ fun _ ↦ norm_nonneg _) (mem p _ hf.norm) (mem q _ hg.norm)

/-- **M. Riesz's theorem**: `‖∑_{k=0}^n ĝ(k) z^k‖_p ≤ C_p ‖g‖_p`, uniformly in `n`, `1 < p < ∞`. -/
theorem exists_circlePow_partialSum_le (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : ℂ → ℂ), ContinuousOn g (sphere 0 1) →
      circlePow p ((partialSum n g).eval ·) ≤ C * circlePow p g := by
  rcases le_or_gt p 2 with hp2 | hp2
  · exact exists_circlePow_partialSum_le_of_le_two hp hp2
  -- the case `p > 2` follows by duality from the conjugate exponent `q`
  set q := p / (p - 1) with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq2 : q ≤ 2 := by
    rw [hq, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨C, hC, hCq⟩ := exists_circlePow_partialSum_le_of_le_two hpq.symm.lt hq2
  refine ⟨C ^ (p - 1), Real.rpow_pos_of_pos hC _, fun n g hg ↦ ?_⟩
  have hgc := continuous_comp_circleExp hg
  set v := partialSum n g with hv
  set h : ℂ → ℂ := fun z ↦ ((‖v.eval z‖ ^ (p - 2) : ℝ) : ℂ) * v.eval z
  have hhc : Continuous h := (continuous_norm_rpow_sub_two_mul hp).comp v.continuous
  have hhθ : Continuous fun θ : ℝ ↦ h (Circle.exp θ) :=
    hhc.comp (continuous_subtypeVal.comp Circle.exp.continuous)
  set I := circlePow p (v.eval ·) with hI
  have hI0 : 0 ≤ I := circlePow_nonneg _ _
  have hG0 : 0 ≤ circlePow p g := circlePow_nonneg _ _
  -- the norm of `h`
  have hnh (z : ℂ) : ‖h z‖ = ‖v.eval z‖ ^ (p - 1) := norm_norm_rpow_sub_two_mul hp _
  have hhq : circlePow q h = I := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hnh, ← Real.rpow_mul (norm_nonneg _), hq, mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)]
  -- `I` as a pairing of `v` with `h`
  have hpair : (I : ℂ) = ∫ θ in (0 : ℝ)..2 * π, v.eval (Circle.exp θ : ℂ) *
      starRingEnd ℂ (h (Circle.exp θ)) := by
    rw [hI, circlePow, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun θ _ ↦
      (mul_conj_norm_rpow_sub_two_mul hp _).symm
  have main : I ≤ circlePow p g ^ (1 / p) * (C * I) ^ (1 / q) := by
    have h1 : I ≤ ∫ θ in (0 : ℝ)..2 * π,
        ‖g (Circle.exp θ)‖ * ‖(partialSum n h).eval (Circle.exp θ : ℂ)‖ := by
      rw [← Real.norm_of_nonneg hI0, ← Complex.norm_real, hpair, hv,
        integral_partialSum_mul_conj_comm n hgc hhθ]
      refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
      simp only [norm_mul, RCLike.norm_conj]
    refine h1.trans ((integral_norm_mul_norm_le hpq (f := g) (g := ((partialSum n h).eval ·)) hgc
      (continuous_eval_circleExp _)).trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (circlePow_nonneg _ _) ?_
      (one_div_nonneg.2 hpq.symm.nonneg)) (Real.rpow_nonneg hG0 _)
    exact hhq ▸ hCq n h hhc.continuousOn
  rcases hI0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h2 : I ^ (1 / p) ≤ circlePow p g ^ (1 / p) * C ^ (1 / q) := by
    have e : I = I ^ (1 / p) * I ^ (1 / q) := by
      rw [← Real.rpow_add h0, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    rw [Real.mul_rpow hC.le hI0, ← mul_assoc] at main
    exact le_of_mul_le_mul_right (e.symm.le.trans main) (Real.rpow_pos_of_pos h0 _)
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) h2 hpq.nonneg
  have hp0 : p ≠ 0 := by linarith
  have e1 : 1 / q * p = p - 1 := by
    rw [hq, one_div_div, div_mul_cancel₀ _ hp0]
  rw [Real.mul_rpow (Real.rpow_nonneg hG0 _) (Real.rpow_nonneg hC.le _),
    ← Real.rpow_mul hI0, ← Real.rpow_mul hG0, ← Real.rpow_mul hC.le, one_div_mul_cancel hp0,
    Real.rpow_one, Real.rpow_one, e1, mul_comm] at h3
  exact h3

end MZ
