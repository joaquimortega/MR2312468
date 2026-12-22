/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Hardy's convexity theorem and dilations of polynomials (M03)

Lemma 6, Lemma 7 and Corollary 8.

## Implementation notes

* Hardy's theorem: the weighted means `e^{as} ∫ |f(e^s e^{iθ})|^p dθ` satisfy a sub-mean-value
  inequality in `s`, from that of `|g|^p` for `g w = e^{aw/p} f (e^w)`; a continuous function with
  this property is convex.  Monotonicity and logarithmic convexity follow.
* Dilations with radius at least `1` are reduced to radius at most `1` with `Polynomial.reflect`,
  without conjugating the coefficients.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p R : ℝ} {f : ℂ → ℂ}

/-! ## Auxiliary facts -/

private theorem circleMap_zero_eq (r θ : ℝ) : circleMap 0 r θ = r * (Circle.exp θ : ℂ) := by
  rw [circleMap_zero, Circle.coe_exp]

private theorem norm_mul_circle {r : ℝ} (hr : 0 ≤ r) (z : Circle) : ‖(r : ℂ) * z‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- The sub-mean-value inequality at the centre of the disc. -/
private theorem circlePow_zero_le (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 R)) {r : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    circlePow p (fun z ↦ f ((0 : ℝ) * z)) ≤ circlePow p (fun z ↦ f (r * z)) := by
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 R := by
    rw [abs_of_nonneg hr]
    exact closedBall_subset_ball hrR
  have han : AnalyticOnNhd ℂ f (closedBall 0 |r|) :=
    (hf.analyticOnNhd isOpen_ball).mono hsub
  have h := han.norm_rpow_le_circleAverage hp.le
  rw [Real.circleAverage_def, smul_eq_mul, le_inv_mul_iff₀ Real.two_pi_pos] at h
  simp only [circleMap_zero_eq] at h
  have h0 : circlePow p (fun z ↦ f ((0 : ℝ) * z)) = 2 * π * ‖f 0‖ ^ p := by
    simp [circlePow]
  rw [h0]
  exact h

/-- A function satisfying the sub-mean-value inequality on the horizontal direction is convex. -/
private theorem convexOn_of_le_average {H : ℝ → ℝ} {L : ℝ} (hc : ContinuousOn H (Iio L))
    (hm : ∀ s ρ : ℝ, 0 < ρ → s + ρ < L →
      H s ≤ (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, H (s + ρ * Real.cos φ)) :
    ConvexOn ℝ (Iio L) H := by
  refine LinearOrder.convexOn_of_lt (convex_Iio L) fun c _ d hd' hcd a b ha hb hab ↦ ?_
  set α : ℝ := (H d - H c) / (d - c) with hα
  set k : ℝ → ℝ := fun x ↦ H x - (H c + α * (x - c)) with hk
  have hsub : Icc c d ⊆ Iio L := fun x hx ↦ lt_of_le_of_lt hx.2 hd'
  have hkc : ContinuousOn k (Icc c d) :=
    (hc.mono hsub).sub (by fun_prop)
  have hdc : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  have hk0 : k c = 0 := by simp [hk]
  have hk1 : k d = 0 := by
    simp only [hk, hα]
    field_simp
    ring
  have key : ∀ x ∈ Icc c d, k x ≤ 0 := by
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hcd.le) hkc
    intro x hx
    refine (hmax hx).trans ?_
    by_contra hM
    push Not at hM
    set S := Icc c d ∩ k ⁻¹' {k x₀}
    have hSc : IsCompact S :=
      isCompact_Icc.of_isClosed_subset
        (hkc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have hSne : S.Nonempty := ⟨x₀, hx₀, rfl⟩
    have hs : sInf S ∈ S := hSc.sInf_mem hSne
    set s := sInf S
    have hks : k s = k x₀ := hs.2
    have hsc : c < s := by
      refine lt_of_le_of_ne hs.1.1 fun h ↦ ?_
      rw [← h, hk0] at hks
      exact hM.ne hks
    have hsd : s < d := by
      refine lt_of_le_of_ne hs.1.2 fun h ↦ ?_
      rw [h, hk1] at hks
      exact hM.ne hks
    set ρ := min (s - c) (d - s)
    have hρ : 0 < ρ := lt_min (sub_pos.2 hsc) (sub_pos.2 hsd)
    have hρ1 : ρ ≤ s - c := min_le_left _ _
    have hρ2 : ρ ≤ d - s := min_le_right _ _
    have hmem : ∀ φ : ℝ, s + ρ * Real.cos φ ∈ Icc c d := by
      intro φ
      have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one φ) hρ.le
      have h2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) hρ.le
      constructor <;> linarith
    have hcont : Continuous fun φ ↦ k (s + ρ * Real.cos φ) :=
      hkc.comp_continuous (by fun_prop) hmem
    have hcontH : Continuous fun φ ↦ H (s + ρ * Real.cos φ) :=
      (hc.mono hsub).comp_continuous (by fun_prop) hmem
    have hlt : (∫ φ in (0 : ℝ)..2 * π, k (s + ρ * Real.cos φ)) <
        ∫ _ in (0 : ℝ)..2 * π, k x₀ := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        Real.two_pi_pos hcont.continuousOn continuousOn_const
        (fun φ _ ↦ hmax (hmem φ)) ⟨π, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
      have hπ : s + ρ * Real.cos π = s - ρ := by rw [Real.cos_pi]; ring
      rw [hπ]
      have hmem' : s - ρ ∈ Icc c d := by constructor <;> linarith
      refine lt_of_le_of_ne (hmax hmem') fun h ↦ ?_
      have : s ≤ s - ρ := csInf_le hSc.bddBelow ⟨hmem', h⟩
      linarith
    have heq : (∫ φ in (0 : ℝ)..2 * π, k (s + ρ * Real.cos φ)) =
        (∫ φ in (0 : ℝ)..2 * π, H (s + ρ * Real.cos φ)) - 2 * π * (H c + α * (s - c)) := by
      have h1 : (fun φ ↦ k (s + ρ * Real.cos φ)) = fun φ ↦
          H (s + ρ * Real.cos φ) - ((H c + α * (s - c)) + α * ρ * Real.cos φ) := by
        funext φ
        simp only [hk]
        ring
      rw [h1, intervalIntegral.integral_sub (hcontH.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_cos]
      simp
      ring
    have hsL : s + ρ < L := lt_of_le_of_lt (by linarith) hd'
    have h := hm s ρ hρ hsL
    rw [le_inv_mul_iff₀ Real.two_pi_pos] at h
    rw [heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← hks] at hlt
    simp only [hk] at hlt
    linarith
  have hx : a * c + b * d ∈ Icc c d := by
    have ha' : a = 1 - b := by linarith
    have h1 := mul_nonneg hb.le (sub_pos.2 hcd).le
    have h2 := mul_nonneg ha.le (sub_pos.2 hcd).le
    subst ha'
    constructor <;> nlinarith
  have h := key _ hx
  simp only [hk, smul_eq_mul] at h ⊢
  have ha' : a = 1 - b := by linarith
  have h2 : α * (a * c + b * d - c) = b * (H d - H c) := by
    rw [hα, ha']
    field_simp
    ring
  rw [h2] at h
  subst ha'
  linarith

/-- The weighted means `s ↦ e^{as} ∫ |f(e^s e^{iθ})|^p dθ` are convex. -/
private theorem convexOn_exp_mul_circlePow (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hR : 0 < R) (a : ℝ) :
    ConvexOn ℝ (Iio (Real.log R))
      (fun s ↦ Real.exp (a * s) * circlePow p (fun z ↦ f (Real.exp s * z))) := by
  set g : ℂ → ℂ := fun w ↦ Complex.exp (a / p * w) * f (Complex.exp w) with hg
  set U : ℂ → ℝ := fun w ↦ ‖g w‖ ^ p with hU
  have hexp : ∀ w : ℂ, w.re < Real.log R → Complex.exp w ∈ ball (0 : ℂ) R := by
    intro w hw
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hR).1 hw
  have hDopen : IsOpen {w : ℂ | w.re < Real.log R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hgd : DifferentiableOn ℂ g {w : ℂ | w.re < Real.log R} := by
    refine DifferentiableOn.mul (by fun_prop) ?_
    exact hf.comp Complex.differentiable_exp.differentiableOn hexp
  have hUc : ContinuousOn U {w : ℂ | w.re < Real.log R} :=
    hgd.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le
  have hUval : ∀ s θ : ℝ,
      U (s + θ * Complex.I) = Real.exp (a * s) * ‖f (Real.exp s * Circle.exp θ)‖ ^ p := by
    intro s θ
    have h1 : Complex.exp (s + θ * Complex.I) = Real.exp s * (Circle.exp θ : ℂ) := by
      rw [Complex.exp_add, Circle.coe_exp, Complex.ofReal_exp]
    have h2 : ‖Complex.exp (a / p * (s + θ * Complex.I))‖ = Real.exp (a / p * s) := by
      rw [Complex.norm_exp]
      congr 1
      rw [← Complex.ofReal_div, Complex.re_ofReal_mul]
      simp
    simp only [hU, hg]
    rw [h1, norm_mul, h2, Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]
    congr 2
    field_simp
  set H : ℝ → ℝ := fun s ↦ Real.exp (a * s) * circlePow p (fun z ↦ f (Real.exp s * z)) with hH
  have hHU : ∀ s : ℝ, H s = ∫ θ in (0 : ℝ)..2 * π, U (s + θ * Complex.I) := by
    intro s
    simp only [hH, circlePow, hUval, intervalIntegral.integral_const_mul]
  have hper : ∀ x c : ℝ, (∫ θ in (0 : ℝ)..2 * π, U (x + (θ + c : ℝ) * Complex.I)) = H x := by
    intro x c
    have hP : Function.Periodic (fun θ : ℝ ↦ U (x + θ * Complex.I)) (2 * π) := by
      intro θ
      simp only [hUval, Circle.periodic_exp θ]
    rw [intervalIntegral.integral_comp_add_right (fun θ : ℝ ↦ U (x + θ * Complex.I)) c,
      hHU, zero_add, add_comm (2 * π) c, hP.intervalIntegral_add_eq c 0, zero_add]
  have hHc : ContinuousOn H (Iio (Real.log R)) := by
    intro s₀ hs₀
    obtain ⟨s₁, h01, h1⟩ := exists_between (show s₀ < Real.log R from hs₀)
    have hV : Continuous fun q : ℝ × ℝ ↦ U ((min q.1 s₁ : ℝ) + q.2 * Complex.I) := by
      refine hUc.comp_continuous (by fun_prop) fun q ↦ ?_
      simpa using Or.inr h1
    have hW : Continuous fun s : ℝ ↦
        ∫ θ in (0 : ℝ)..2 * π, U ((min s s₁ : ℝ) + θ * Complex.I) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s θ : ℝ ↦ U ((min s s₁ : ℝ) + θ * Complex.I)) hV _ _
    refine (hW.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h01] with s hs
    rw [hHU, min_eq_left (le_of_lt hs)]
  refine convexOn_of_le_average hHc fun s ρ hρ hsρ ↦ ?_
  have hre : ∀ θ φ : ℝ, (circleMap (s + θ * Complex.I) ρ φ).re = s + ρ * Real.cos φ := by
    intro θ φ
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have hlt : ∀ φ : ℝ, s + ρ * Real.cos φ < Real.log R := by
    intro φ
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one φ) hρ.le
    linarith
  have hW : Continuous fun q : ℝ × ℝ ↦ U (circleMap (s + q.1 * Complex.I) ρ q.2) := by
    refine hUc.comp_continuous (by unfold circleMap; fun_prop) fun q ↦ ?_
    change (circleMap _ _ _).re < _
    rw [hre]
    exact hlt _
  have hsub : ∀ θ : ℝ, U (s + θ * Complex.I) ≤
      (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, U (circleMap (s + θ * Complex.I) ρ φ) := by
    intro θ
    have han : AnalyticOnNhd ℂ g (closedBall (s + θ * Complex.I) |ρ|) := by
      refine (hgd.analyticOnNhd hDopen).mono fun w hw ↦ ?_
      rw [mem_closedBall, dist_eq_norm, abs_of_pos hρ] at hw
      have h := (Complex.re_le_norm _).trans hw
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
        add_zero] at h
      change w.re < Real.log R
      linarith
    exact han.norm_rpow_le_circleAverage hp.le
  have hinner : Continuous fun θ : ℝ ↦
      ∫ φ in (0 : ℝ)..2 * π, U (circleMap (s + θ * Complex.I) ρ φ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ : ℝ ↦ U (circleMap (s + θ * Complex.I) ρ φ)) hW _ _
  have hleft : Continuous fun θ : ℝ ↦ U (s + θ * Complex.I) := by
    refine hUc.comp_continuous (by fun_prop) fun θ ↦ ?_
    simpa using (by linarith : s < Real.log R)
  have h1 : H s ≤ ∫ θ in (0 : ℝ)..2 * π,
      (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, U (circleMap (s + θ * Complex.I) ρ φ) := by
    rw [hHU]
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le (hleft.intervalIntegrable _ _)
      ((hinner.const_mul _).intervalIntegrable _ _) fun θ _ ↦ hsub θ
  have hswap : (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
        U (circleMap (s + θ * Complex.I) ρ φ)) =
      ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π,
        U (circleMap (s + θ * Complex.I) ρ φ) := by
    refine intervalIntegral_intervalIntegral_swap ?_
    exact hW.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
      |>.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegral.integral_const_mul, hswap] at h1
  have h2 : ∀ φ : ℝ, (∫ θ in (0 : ℝ)..2 * π, U (circleMap (s + θ * Complex.I) ρ φ)) =
      H (s + ρ * Real.cos φ) := by
    intro φ
    rw [← hper (s + ρ * Real.cos φ) (ρ * Real.sin φ)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 1
    rw [circleMap, Complex.exp_mul_I]
    push_cast
    ring
  simp only [h2] at h1
  exact h1

/-- **Lemma 6** (Hardy), monotonicity: `r ↦ ∫₀^{2π} |f(re^{iθ})|^p dθ` is increasing. -/
theorem lemma6_monotoneOn (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 R)) :
    MonotoneOn (fun r : ℝ ↦ circlePow p (fun z ↦ f (r * z))) (Ico 0 R) := by
  intro r hr r' hr' hrr'
  rcases hr.1.eq_or_lt with h0 | h0
  · subst h0
    exact circlePow_zero_le hp hf hr'.1 hr'.2
  rcases hrr'.eq_or_lt with h | hrr
  · rw [h]
  have hr'0 : 0 < r' := h0.trans hrr
  have hR : 0 < R := hr'0.trans hr'.2
  set H : ℝ → ℝ := fun s ↦ circlePow p (fun z ↦ f (Real.exp s * z)) with hH
  have hconv : ConvexOn ℝ (Iio (Real.log R)) H := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using convexOn_exp_mul_circlePow hp hf hR 0
  have hcont : ContinuousOn (fun z ↦ ‖f z‖ ^ p) (closedBall 0 r') :=
    (hf.continuousOn.mono (closedBall_subset_ball hr'.2)).norm.rpow_const fun _ _ ↦ Or.inr hp.le
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r').exists_bound_of_continuousOn hcont
  have hbd : ∀ u ≤ Real.log r', H u ≤ B * (2 * π) := by
    intro u hu
    have hu' : Real.exp u ≤ r' := (Real.le_log_iff_exp_le hr'0).1 hu
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := B)
      (f := fun θ ↦ ‖f (Real.exp u * Circle.exp θ)‖ ^ p) fun θ _ ↦ by
        refine hB _ ?_
        rw [mem_closedBall_zero_iff, norm_mul_circle (Real.exp_pos u).le]
        exact hu'
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
    exact (le_abs_self _).trans h
  have hst : Real.log r < Real.log r' := Real.log_lt_log h0 hrr
  have htR : Real.log r' < Real.log R := Real.log_lt_log hr'0 hr'.2
  have key : H (Real.log r) ≤ H (Real.log r') := by
    by_contra hcon
    push Not at hcon
    set s := Real.log r
    set t := Real.log r'
    set m := (H s - H t) / (t - s) with hm
    have hm0 : 0 < m := div_pos (sub_pos.2 hcon) (sub_pos.2 hst)
    set d := (|B * (2 * π) - H s| + 1) / m with hd
    have hd0 : 0 < d := by positivity
    have hu : s - d < s := by linarith
    have h := hconv.slope_mono_adjacent (x := s - d) (y := s) (z := t)
      (show s - d < Real.log R by linarith) htR hu hst
    have h1 : (H t - H s) / (t - s) = -m := by rw [hm, ← neg_div, neg_sub]
    rw [h1, sub_sub_cancel, div_le_iff₀ hd0] at h
    have h2 : m * d = |B * (2 * π) - H s| + 1 := by
      rw [hd]
      field_simp
    have h3 := hbd (s - d) (by linarith)
    have h4 := le_abs_self (B * (2 * π) - H s)
    linarith
  simpa only [hH, Real.exp_log h0, Real.exp_log hr'0] using key

/-- **Lemma 6** (Hardy), convexity: `log ∫₀^{2π} |f(re^{iθ})|^p dθ` is a convex function of
`log r`. -/
theorem lemma6_logConvex (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 R)) {r₀ r₁ t : ℝ}
    (h₀ : r₀ ∈ Ioo 0 R) (h₁ : r₁ ∈ Ioo 0 R) (ht : t ∈ Icc (0 : ℝ) 1) :
    circlePow p (fun z ↦ f ((r₀ ^ (1 - t) * r₁ ^ t : ℝ) * z)) ≤
      circlePow p (fun z ↦ f (r₀ * z)) ^ (1 - t) * circlePow p (fun z ↦ f (r₁ * z)) ^ t := by
  have hR : 0 < R := h₀.1.trans h₀.2
  have hnn : ∀ g : ℂ → ℂ, 0 ≤ circlePow p g := circlePow_nonneg p
  rcases ht.1.eq_or_lt with h | ht0
  · subst h
    simp
  rcases ht.2.eq_or_lt with h | ht1
  · subst h
    simp
  rcases eq_or_ne r₀ r₁ with h | hne
  · subst h
    have h1 : r₀ ^ (1 - t) * r₀ ^ t = r₀ := by
      rw [← Real.rpow_add h₀.1, sub_add_cancel, Real.rpow_one]
    rw [h1, ← Real.rpow_add_of_nonneg (hnn _) (by linarith) ht0.le, sub_add_cancel,
      Real.rpow_one]
  set s₀ := Real.log r₀ with hs₀
  set s₁ := Real.log r₁ with hs₁
  set s := (1 - t) * s₀ + t * s₁ with hs
  have hr : r₀ ^ (1 - t) * r₁ ^ t = Real.exp s := by
    rw [Real.rpow_def_of_pos h₀.1, Real.rpow_def_of_pos h₁.1, ← Real.exp_add, hs]
    congr 1
    ring
  have hs01 : s₀ ≠ s₁ := fun h ↦ hne (Real.log_injOn_pos h₀.1 h₁.1 h)
  set I : ℝ → ℝ := fun u ↦ circlePow p (fun z ↦ f (Real.exp u * z)) with hI
  have hI0 : circlePow p (fun z ↦ f (r₀ * z)) = I s₀ := by
    simp only [hI, hs₀, Real.exp_log h₀.1]
  have hI1 : circlePow p (fun z ↦ f (r₁ * z)) = I s₁ := by
    simp only [hI, hs₁, Real.exp_log h₁.1]
  rw [hr, hI0, hI1]
  change I s ≤ I s₀ ^ (1 - t) * I s₁ ^ t
  have hconv : ∀ a : ℝ, Real.exp (a * s) * I s ≤
      (1 - t) * (Real.exp (a * s₀) * I s₀) + t * (Real.exp (a * s₁) * I s₁) := by
    intro a
    exact (convexOn_exp_mul_circlePow hp hf hR a).2
      (show s₀ < Real.log R from Real.log_lt_log h₀.1 h₀.2)
      (show s₁ < Real.log R from Real.log_lt_log h₁.1 h₁.2)
      (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
  have hrpow : 0 ≤ I s₀ ^ (1 - t) * I s₁ ^ t :=
    mul_nonneg (Real.rpow_nonneg (hnn _) _) (Real.rpow_nonneg (hnn _) _)
  -- If one of the two means vanishes, then so does the mean at `s`.
  have hvanish : ∀ c K : ℝ, c ≠ 0 → (∀ a : ℝ, Real.exp (a * s) * I s ≤
      K * Real.exp (a * (s + c))) → I s ≤ 0 := by
    intro c K hc h
    have h' : ∀ x : ℝ, I s ≤ K * Real.exp x := by
      intro x
      have h2 := h (x / c)
      have h3 : x / c * (s + c) = x / c * s + x := by field_simp
      rw [h3, Real.exp_add, mul_left_comm] at h2
      exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
    have htend : Tendsto (fun x ↦ K * Real.exp x) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.const_mul K
    exact ge_of_tendsto' htend h'
  have hd : s₁ - s₀ ≠ 0 := sub_ne_zero.2 hs01.symm
  rcases (hnn (fun z ↦ f (Real.exp s₀ * z))).eq_or_lt with h00 | h00
  · change 0 = I s₀ at h00
    refine le_trans (hvanish (s₁ - s) (t * I s₁) ?_ fun a ↦ ?_) hrpow
    · have : s₁ - s = (1 - t) * (s₁ - s₀) := by rw [hs]; ring
      rw [this]
      exact mul_ne_zero (by linarith) hd
    · refine (hconv a).trans_eq ?_
      rw [← h00, add_sub_cancel]
      ring
  rcases (hnn (fun z ↦ f (Real.exp s₁ * z))).eq_or_lt with h10 | h10
  · change 0 = I s₁ at h10
    refine le_trans (hvanish (s₀ - s) ((1 - t) * I s₀) ?_ fun a ↦ ?_) hrpow
    · have : s₀ - s = -(t * (s₁ - s₀)) := by rw [hs]; ring
      rw [this]
      exact neg_ne_zero.2 (mul_ne_zero ht0.ne' hd)
    · refine (hconv a).trans_eq ?_
      rw [← h10, add_sub_cancel]
      ring
  change 0 < I s₀ at h00
  change 0 < I s₁ at h10
  set a := (Real.log (I s₁) - Real.log (I s₀)) / (s₀ - s₁) with ha
  set K := Real.exp (a * s₀) * I s₀ with hK
  have hK0 : 0 < K := mul_pos (Real.exp_pos _) h00
  have hK1 : Real.exp (a * s₁) * I s₁ = K := by
    rw [hK]
    conv_lhs => rw [← Real.exp_log h10]
    conv_rhs => rw [← Real.exp_log h00]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have : a * (s₀ - s₁) = Real.log (I s₁) - Real.log (I s₀) := by
      rw [ha, div_mul_cancel₀ _ (sub_ne_zero.2 hs01)]
    linear_combination -this
  have h := hconv a
  rw [hK1, ← hK] at h
  have h' : Real.exp (a * s) * I s ≤ K := h.trans_eq (by ring)
  have e0 : I s₀ = Real.exp (Real.log K - a * s₀) := by
    rw [Real.exp_sub, Real.exp_log hK0, hK, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  have e1 : I s₁ = Real.exp (Real.log K - a * s₁) := by
    rw [Real.exp_sub, Real.exp_log hK0, ← hK1, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  have e2 : I s₀ ^ (1 - t) * I s₁ ^ t = Real.exp (Real.log K - a * s) := by
    rw [e0, e1, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, hs]
    congr 1
    ring
  rw [e2, Real.exp_sub, Real.exp_log hK0, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h'

/-- The reflected polynomial controls `q` outside the unit disc. -/
private theorem eval_eq_eval_reflect {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {x : ℂ}
    (hx : x ≠ 0) : q.eval x = (q.reflect n).eval x⁻¹ * x ^ n := by
  have := invertibleOfNonzero hx
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) x n q hq
  rwa [invOf_eq_inv, eval₂_id, eval₂_id, eq_comm] at h

private theorem norm_eval_eq_norm_eval_reflect {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n)
    (z : Circle) : ‖(q.reflect n).eval ((z : ℂ)⁻¹)‖ = ‖q.eval (z : ℂ)‖ := by
  rw [eval_eq_eval_reflect hq z.coe_ne_zero, norm_mul, norm_pow, Circle.norm_coe, one_pow,
    mul_one]

private theorem differentiableOn_eval (q : ℂ[X]) (s : Set ℂ) :
    DifferentiableOn ℂ (fun z ↦ q.eval z) s :=
  q.differentiable.differentiableOn

/-- For `r ≥ 1` and `q` of degree at most `n`, `‖q(r·)‖_p ≤ r^n ‖q‖_p`. -/
theorem circlePow_dilate_le (hp : 0 < p) {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {r : ℝ}
    (hr : 1 ≤ r) :
    circlePow p (fun z ↦ q.eval (r * z)) ≤ (r ^ n) ^ p * circlePow p (q.eval ·) := by
  have hr0 : 0 < r := by linarith
  set q' := q.reflect n with hq'
  have h1 : circlePow p (fun z ↦ q.eval (r * z)) =
      (r ^ n) ^ p * circlePow p (fun z ↦ q'.eval ((r⁻¹ : ℝ) * z)) := by
    rw [← circlePow_mul_inv p (fun z ↦ q'.eval ((r⁻¹ : ℝ) * z)) 1]
    simp only [circlePow, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hx : (r : ℂ) * Circle.exp θ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') (Circle.coe_ne_zero _)
    simp only [Circle.coe_one, one_mul]
    rw [eval_eq_eval_reflect hq hx, norm_mul, norm_pow, norm_mul_circle hr0.le,
      Real.mul_rpow (norm_nonneg _) (by positivity), mul_comm, mul_inv, Complex.ofReal_inv]
  have h2 : circlePow p (fun z ↦ q'.eval ((r⁻¹ : ℝ) * z)) ≤ circlePow p (q.eval ·) := by
    have hmono := lemma6_monotoneOn (R := 2) hp (differentiableOn_eval q' _)
      (show r⁻¹ ∈ Ico (0 : ℝ) 2 from
        ⟨by positivity, (inv_le_one_of_one_le₀ hr).trans_lt one_lt_two⟩)
      (show (1 : ℝ) ∈ Ico (0 : ℝ) 2 by norm_num) (inv_le_one_of_one_le₀ hr)
    refine hmono.trans_eq ?_
    simp only [Complex.ofReal_one, one_mul]
    rw [← circlePow_mul_inv p (fun z ↦ q'.eval z) 1]
    simp only [circlePow, Circle.coe_one, one_mul, hq',
      norm_eval_eq_norm_eval_reflect hq]
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem pow_le_exp_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ (n + 1) / n) : r ^ n ≤ Real.exp 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h : r ≤ Real.exp (1 / n) := by
    refine hr.trans (le_of_eq_of_le ?_ (Real.add_one_le_exp _))
    field_simp
    ring
  calc r ^ n ≤ Real.exp (1 / n) ^ n := pow_le_pow_left₀ hr0 h n
    _ = Real.exp 1 := by rw [← Real.exp_natCast_mul, mul_one_div_cancel hn0]

private theorem circlePow_dilate_le_exp (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.natDegree ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (n + 1) / n) :
    circlePow p (fun z ↦ q.eval (r * z)) ≤ Real.exp p * circlePow p (q.eval ·) := by
  have hI : 0 ≤ circlePow p (q.eval ·) := circlePow_nonneg _ _
  rcases le_total r 1 with h1 | h1
  · have hmono := lemma6_monotoneOn (R := 2) hp (differentiableOn_eval q _)
      (show r ∈ Ico (0 : ℝ) 2 from ⟨hr0, h1.trans_lt one_lt_two⟩)
      (show (1 : ℝ) ∈ Ico (0 : ℝ) 2 by norm_num) h1
    simp only [Complex.ofReal_one, one_mul] at hmono
    exact hmono.trans (le_mul_of_one_le_left hI (Real.one_le_exp hp.le))
  · refine (circlePow_dilate_le hp hq h1).trans (mul_le_mul_of_nonneg_right ?_ hI)
    rw [← Real.exp_one_rpow p]
    exact Real.rpow_le_rpow (by positivity) (pow_le_exp_one hn hr0 hr) hp.le

private theorem inv_radius_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : (n : ℝ) / (n + 1) ≤ r) :
    0 < r ∧ r⁻¹ ≤ (n + 1) / n := by
  have : (0 : ℝ) < n := by positivity
  have h : (0 : ℝ) < n / (n + 1) := by positivity
  refine ⟨h.trans_le hr, ?_⟩
  rw [← inv_div]
  exact inv_anti₀ h hr

private theorem eval_comp_C_mul_X (q : ℂ[X]) (c x : ℂ) :
    (q.comp (C c * X)).eval x = q.eval (c * x) := by
  simp

private theorem natDegree_comp_C_mul_X_le {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) (c : ℂ) :
    (q.comp (C c * X)).natDegree ≤ n := by
  refine natDegree_comp_le.trans ((Nat.mul_le_mul hq ?_).trans (mul_one n).le)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

/-- **Lemma 7**, `0 < p < ∞`: the norms of `q` on the circles of radii between `n / (n + 1)` and
`(n + 1) / n` are comparable, with constant `e`. -/
theorem lemma7 (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.natDegree ≤ n) {r : ℝ}
    (hr : r ∈ Icc ((n : ℝ) / (n + 1)) ((n + 1) / n)) :
    Real.exp (-p) * circlePow p (q.eval ·) ≤ circlePow p (fun z ↦ q.eval (r * z)) ∧
      circlePow p (fun z ↦ q.eval (r * z)) ≤ Real.exp p * circlePow p (q.eval ·) := by
  obtain ⟨hr0, hrinv⟩ := inv_radius_le hn hr.1
  refine ⟨?_, circlePow_dilate_le_exp hp hn hq hr0.le hr.2⟩
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  rcases le_total 1 r with h1 | _
  · have hmono := lemma6_monotoneOn (R := r + 1) hp (differentiableOn_eval q _)
      (show (1 : ℝ) ∈ Ico (0 : ℝ) (r + 1) from ⟨zero_le_one, by linarith⟩)
      (show r ∈ Ico (0 : ℝ) (r + 1) from ⟨hr0.le, by linarith⟩) h1
    simp only [Complex.ofReal_one, one_mul] at hmono
    exact hmono.trans (le_mul_of_one_le_left (circlePow_nonneg _ _) (Real.one_le_exp hp.le))
  · have h := circlePow_dilate_le_exp hp hn (natDegree_comp_C_mul_X_le hq (r : ℂ))
      (inv_nonneg.2 hr0.le) hrinv
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    simp only [eval_comp_C_mul_X, Complex.ofReal_inv, mul_inv_cancel_left₀ hr'] at h
    exact h

private theorem iSup_dilate_le {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.natDegree ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (n + 1) / n) :
    (⨆ z : Circle, ‖q.eval (r * z : ℂ)‖) ≤ Real.exp 1 * ⨆ z : Circle, ‖q.eval (z : ℂ)‖ := by
  set S := ⨆ z : Circle, ‖q.eval (z : ℂ)‖
  have hbdd : BddAbove (range fun z : Circle ↦ ‖q.eval (z : ℂ)‖) :=
    (isCompact_range (by fun_prop)).bddAbove
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  -- the maximum principle in the closed unit disc
  have hmax : ∀ (g : ℂ[X]) (M : ℝ), (∀ z : Circle, ‖g.eval (z : ℂ)‖ ≤ M) →
      ∀ x : ℂ, ‖x‖ ≤ 1 → ‖g.eval x‖ ≤ M := by
    intro g M hg x hx
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1)
      isBounded_ball g.differentiable.diffContOnCl (fun w hw ↦ ?_) ?_
    · rw [frontier_ball _ one_ne_zero] at hw
      exact hg ⟨w, hw⟩
    · rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
  refine ciSup_le fun z ↦ ?_
  rcases le_total r 1 with h1 | h1
  · refine (hmax q S (fun w ↦ le_ciSup hbdd w) _ ?_).trans
      (le_mul_of_one_le_left hS0 (Real.one_le_exp zero_le_one))
    rwa [norm_mul_circle hr0]
  · have hr' : 0 < r := by linarith
    have hx : (r : ℂ) * z ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr'.ne') z.coe_ne_zero
    have h := hmax (q.reflect n) S (fun w ↦ by
      have h' := norm_eval_eq_norm_eval_reflect hq w⁻¹
      rw [Circle.coe_inv, inv_inv] at h'
      rw [h', ← Circle.coe_inv]
      exact le_ciSup hbdd w⁻¹) ((r : ℂ) * z)⁻¹ (by
        rw [norm_inv, norm_mul_circle hr0]
        exact inv_le_one_of_one_le₀ h1)
    rw [eval_eq_eval_reflect hq hx, norm_mul, norm_pow, norm_mul_circle hr0, mul_comm]
    exact mul_le_mul (pow_le_exp_one hn hr0 hr) h (norm_nonneg _) (Real.exp_pos _).le

/-- **Lemma 7**, `p = ∞`. -/
theorem lemma7_sup {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.natDegree ≤ n) {r : ℝ}
    (hr : r ∈ Icc ((n : ℝ) / (n + 1)) ((n + 1) / n)) :
    Real.exp (-1) * (⨆ z : Circle, ‖q.eval (z : ℂ)‖) ≤ ⨆ z : Circle, ‖q.eval (r * z : ℂ)‖ ∧
      (⨆ z : Circle, ‖q.eval (r * z : ℂ)‖) ≤
        Real.exp 1 * ⨆ z : Circle, ‖q.eval (z : ℂ)‖ := by
  obtain ⟨hr0, hrinv⟩ := inv_radius_le hn hr.1
  refine ⟨?_, iSup_dilate_le hn hq hr0.le hr.2⟩
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have h := iSup_dilate_le hn (natDegree_comp_C_mul_X_le hq (r : ℂ))
    (inv_nonneg.2 hr0.le) hrinv
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  simp only [eval_comp_C_mul_X, Complex.ofReal_inv, mul_inv_cancel_left₀ hr'] at h
  exact h

/-- **Corollary 8**: `‖q‖_{L^p(𝕋)}^p` is comparable to `n ‖q‖_{L^p(C_n)}^p`, where `C_n` is the
annulus `1 - 1/n < |z| < 1 + 1/n`. -/
theorem corollary8 (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (q : ℂ[X]), 1 ≤ n → q.natDegree ≤ n →
      C⁻¹ * circlePow p (q.eval ·) ≤
          n * ∫ z in {z : ℂ | 1 - 1 / (n : ℝ) < ‖z‖ ∧ ‖z‖ < 1 + 1 / n}, ‖q.eval z‖ ^ p ∧
        n * ∫ z in {z : ℂ | 1 - 1 / (n : ℝ) < ‖z‖ ∧ ‖z‖ < 1 + 1 / n}, ‖q.eval z‖ ^ p ≤
          C * circlePow p (q.eval ·) := by
  refine ⟨4 * Real.exp p, by positivity, fun n q hn hq ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast hn
  have hn2 : (0 : ℝ) < 1 / n := by positivity
  set a := 1 - 1 / (n : ℝ) with ha
  set b := 1 + 1 / (n : ℝ) with hb
  have ha0 : 0 ≤ a := by linarith
  have hab : a ≤ b := by linarith
  set I := circlePow p (q.eval ·)
  have hI0 : 0 ≤ I := circlePow_nonneg _ _
  set J : ℝ → ℝ := fun r ↦ circlePow p (fun z ↦ q.eval (r * z)) with hJ
  have hJ0 : ∀ r, 0 ≤ J r := fun r ↦ circlePow_nonneg _ _
  have hJc : Continuous J := by
    have h : Continuous fun x : ℝ × ℝ ↦ ‖q.eval (x.1 * (Circle.exp x.2 : ℂ))‖ ^ p :=
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r θ : ℝ ↦ ‖q.eval (r * (Circle.exp θ : ℂ))‖ ^ p) h _ _
  set g : ℂ → ℝ := fun z ↦ ‖q.eval z‖ ^ p with hg
  have hgc : Continuous g := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le
  have hpolar : (∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, g z) = ∫ r in a..b, r * J r := by
    set A := {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b} with hA
    have hAc : IsCompact A := by
      refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset ?_ fun z hz ↦ ?_
      · exact (isClosed_le continuous_const
          (continuous_norm.comp (continuous_id.sub continuous_const))).inter
          (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
      · simpa using hz.2
    have hae : ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} : Set ℂ) =ᵐ[volume] A := by
      have hs : ∀ r : ℝ, ∀ᵐ z : ℂ, ‖z‖ ≠ r := by
        intro r
        have h : volume (sphere (0 : ℂ) r) = 0 := Measure.addHaar_sphere _ _ _
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with z hz
        simpa using hz
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [hs a, hs b] with z h1 h2
      simp only [hA, sub_zero, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.1.le, h.2.le⟩,
        fun h ↦ ⟨lt_of_le_of_ne h.1 h1.symm, lt_of_le_of_ne h.2 h2⟩⟩
    rw [setIntegral_congr_set hae, hA,
      TauCeti.integral_annulus_eq_integral_circleMap ha0 hab (hgc.continuousOn.integrableOn_compact
        hAc)]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hP : Function.Periodic (fun θ ↦ g (circleMap 0 r θ)) (2 * π) :=
      (periodic_circleMap 0 r).comp g
    have h := hP.intervalIntegral_add_eq (-π) 0
    rw [zero_add, show -π + 2 * π = π by ring] at h
    change r • _ = r * J r
    rw [h, smul_eq_mul]
    simp only [hg, hJ, circlePow, circleMap_zero_eq]
  rw [hpolar]
  have hint : ∀ c d : ℝ, IntervalIntegrable (fun r ↦ r * J r) volume c d :=
    fun c d ↦ (continuous_id.mul hJc).intervalIntegrable c d
  have hlow : I * (1 / n) ≤ ∫ r in a..b, r * J r := by
    have h1 : (∫ _ in (1 : ℝ)..b, I) ≤ ∫ r in (1 : ℝ)..b, r * J r := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hint _ _) fun r hr ↦ ?_
      have hmono := lemma6_monotoneOn (R := b + 1) hp (differentiableOn_eval q _)
        (show (1 : ℝ) ∈ Ico (0 : ℝ) (b + 1) from ⟨zero_le_one, by linarith⟩)
        (show r ∈ Ico (0 : ℝ) (b + 1) from ⟨by linarith [hr.1], by linarith [hr.2]⟩) hr.1
      simp only [Complex.ofReal_one, one_mul] at hmono
      exact hmono.trans (le_mul_of_one_le_left (hJ0 r) hr.1)
    have h2 : (∫ r in (1 : ℝ)..b, r * J r) ≤ ∫ r in a..b, r * J r := by
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl ?_
        (hint _ _)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr ↦ ?_)
      exact mul_nonneg (ha0.trans hr.1.le) (hJ0 r)
    rw [intervalIntegral.integral_const, smul_eq_mul, show b - 1 = 1 / (n : ℝ) by
      rw [hb]; ring, mul_comm] at h1
    exact h1.trans h2
  have hup : (∫ r in a..b, r * J r) ≤ 2 * (Real.exp p * I) * (2 / n) := by
    have h1 : (∫ r in a..b, r * J r) ≤ ∫ _ in a..b, 2 * (Real.exp p * I) := by
      refine intervalIntegral.integral_mono_on hab (hint _ _) intervalIntegrable_const
        fun r hr ↦ ?_
      have hr0 : 0 ≤ r := ha0.trans hr.1
      have hrb : r ≤ (n + 1) / n := by
        refine hr.2.trans_eq ?_
        rw [hb]
        field_simp
      exact mul_le_mul (by linarith [hr.2]) (circlePow_dilate_le_exp hp hn hq hr0 hrb)
        (hJ0 r) zero_le_two
    rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = 2 / (n : ℝ) by
      rw [ha, hb]; ring, mul_comm] at h1
    exact h1
  constructor
  · have h1 : I ≤ n * ∫ r in a..b, r * J r := by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hlow hn0.le)
      field_simp
    refine le_trans ?_ h1
    refine mul_le_of_le_one_left hI0 (inv_le_one_of_one_le₀ ?_)
    linarith [Real.one_le_exp hp.le]
  · refine (mul_le_mul_of_nonneg_left hup hn0.le).trans_eq ?_
    field_simp
    ring

end MZ
