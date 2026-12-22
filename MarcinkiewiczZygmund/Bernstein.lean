/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic
public import TauCeti.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Bernstein's inequality in `L^p`, `0 < p ≤ ∞` (M02)

Theorem 4 for all `p > 0`, with the constant `n`, from Mahler's inequality `M(q') ≤ n M(q)` for the
Mahler measure.

## Implementation notes

* Mahler's inequality: `q` is compared with the polynomial `R` obtained by reflecting the roots of
  `q` outside the closed unit disc, `|q'| ≤ |R'|` on the circle, and Gauss-Lucas applies to `R`.
  The comparison is only needed off the roots of `q`, so no continuity argument is used.
* The exchange of integrals for the mean over `w`, `|w| = a`, uses Fubini for the integrable
  function `log |U θ - a e^{iφ}|`, instead of Tonelli for `K - log |…|` as in the blueprint.
* In the formula `u ^ p = p² ∫ a^{p-1} log⁺ (u / a) da` the antiderivative is used directly, without
  the substitution `a = u s`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ}

/-! ## Mahler's inequality -/

/-- The logarithmic derivative of a product of polynomials. -/
private lemma eval_derivative_prod_div (z : ℂ) (s : Multiset ℂ[X]) (h : ∀ f ∈ s, f.eval z ≠ 0) :
    s.prod.derivative.eval z / s.prod.eval z =
      (s.map fun f ↦ f.derivative.eval z / f.eval z).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons f s ih =>
    have hf : f.eval z ≠ 0 := h f (Multiset.mem_cons_self _ _)
    have hs : ∀ g ∈ s, g.eval z ≠ 0 := fun g hg ↦ h g (Multiset.mem_cons_of_mem hg)
    have hs0 : s.prod.eval z ≠ 0 := by
      rw [eval_multiset_prod]
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      obtain ⟨g, hg, hg0⟩ := Multiset.mem_map.1 h0
      exact hs g hg hg0
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, ← ih hs, derivative_mul,
      eval_add, eval_mul, eval_mul, eval_mul]
    field_simp

/-- The factor of the reflected polynomial attached to the root `α`. -/
private def reflFactor (α : ℂ) : ℂ[X] :=
  if ‖α‖ ≤ 1 then X - C α else 1 - C (starRingEnd ℂ α) * X

/-- On the circle the reflected factor has the modulus of `z - α`. -/
private lemma norm_eval_reflFactor {z : ℂ} (hz : ‖z‖ = 1) (α : ℂ) :
    ‖(reflFactor α).eval z‖ = ‖z - α‖ := by
  unfold reflFactor
  split_ifs
  · simp
  · have h1 : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj']; simp [hz]
    have h2 : 1 - starRingEnd ℂ α * z = z * starRingEnd ℂ (z - α) := by
      rw [map_sub, mul_sub, h1, mul_comm]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [h2, norm_mul, Complex.norm_conj, hz, one_mul]

/-- The reflected factor has degree `1` and leading coefficient of modulus `max 1 |α|`. -/
private lemma norm_leadingCoeff_reflFactor (α : ℂ) :
    ‖(reflFactor α).leadingCoeff‖ = max 1 ‖α‖ ∧ (reflFactor α).natDegree = 1 := by
  unfold reflFactor
  split_ifs with h
  · rw [leadingCoeff_X_sub_C, natDegree_X_sub_C, max_eq_left h]
    simp
  · have h0 : starRingEnd ℂ α ≠ 0 := by
      rw [_root_.map_ne_zero]
      rintro rfl
      simp at h
    have e : (1 - C (starRingEnd ℂ α) * X : ℂ[X]) = C (-starRingEnd ℂ α) * X + C 1 := by
      rw [C_neg, C_1]; ring
    rw [e, leadingCoeff_linear (neg_ne_zero.2 h0), natDegree_linear (neg_ne_zero.2 h0),
      norm_neg, Complex.norm_conj, max_eq_right (le_of_not_ge h)]
    simp

/-- The zero of the reflected factor lies in the closed unit disc. -/
private lemma norm_le_one_of_eval_reflFactor_eq_zero {α z : ℂ}
    (h : (reflFactor α).eval z = 0) : ‖z‖ ≤ 1 := by
  unfold reflFactor at h
  split_ifs at h with hα
  · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
    rwa [h]
  · simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at h
    have := congrArg norm h
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg z]

/-- The real and imaginary parts of the terms of `z q'/q` and of `z R'/R`. -/
private lemma reflFactor_logDeriv {α z : ℂ} (hz : ‖z‖ = 1) (hzα : z - α ≠ 0) :
    |(z / (z - α)).re| ≤
        (z * ((reflFactor α).derivative.eval z / (reflFactor α).eval z)).re ∧
      (z * ((reflFactor α).derivative.eval z / (reflFactor α).eval z)).im =
        (z / (z - α)).im := by
  have hN : 0 < Complex.normSq (z - α) := Complex.normSq_pos.2 hzα
  have hz2 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    simpa using this
  have key : 2 * (z / (z - α)).re - 1 = (1 - ‖α‖ ^ 2) / Complex.normSq (z - α) := by
    rw [eq_div_iff hN.ne', ← Complex.normSq_eq_norm_sq, Complex.div_re]
    field_simp
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    linear_combination hz2
  unfold reflFactor
  split_ifs with h
  · have e : z * ((X - C α).derivative.eval z / (X - C α).eval z) = z / (z - α) := by
      simp [div_eq_mul_inv]
    rw [e]
    refine ⟨?_, rfl⟩
    have : 0 ≤ (1 - ‖α‖ ^ 2) / Complex.normSq (z - α) :=
      div_nonneg (by nlinarith [norm_nonneg α]) hN.le
    rw [abs_of_nonneg (by linarith)]
  · have hlt : (1 - ‖α‖ ^ 2) / Complex.normSq (z - α) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [norm_nonneg α]) hN
    have h1 : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj']; simp [hz]
    have h2 : 1 - starRingEnd ℂ α * z = z * starRingEnd ℂ (z - α) := by
      rw [map_sub, mul_sub, h1, mul_comm]
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    have hc : starRingEnd ℂ (z - α) ≠ 0 := by rwa [_root_.map_ne_zero]
    have e : z * ((1 - C (starRingEnd ℂ α) * X).derivative.eval z /
        (1 - C (starRingEnd ℂ α) * X).eval z) = 1 - starRingEnd ℂ (z / (z - α)) := by
      have hd : (1 - C (starRingEnd ℂ α) * X).derivative.eval z = -starRingEnd ℂ α := by
        simp
      have he : (1 - C (starRingEnd ℂ α) * X).eval z = z * starRingEnd ℂ (z - α) := by
        rw [← h2]; simp
      have hcz : starRingEnd ℂ z = z⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [hd, he, map_div₀, hcz]
      rw [map_sub, hcz] at hc ⊢
      have h3 : 1 - z * starRingEnd ℂ α ≠ 0 := by
        have : z⁻¹ - starRingEnd ℂ α = z⁻¹ * (1 - z * starRingEnd ℂ α) := by field_simp
        rw [this] at hc
        exact right_ne_zero_of_mul hc
      field_simp
      ring
    rw [e, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    refine ⟨?_, by ring⟩
    rw [abs_le]
    constructor <;> linarith

/-- On the unit circle, `|q'| ≤ |R'|` where `R` is obtained from `q` by reflecting the roots
outside the disc. -/
private lemma norm_eval_derivative_le_refl (a : ℂ) (s : Multiset ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hs : z ∉ s) :
    ‖(C a * (s.map fun α ↦ X - C α).prod).derivative.eval z‖ ≤
      ‖(C a * (s.map reflFactor).prod).derivative.eval z‖ := by
  set P := (s.map fun α ↦ X - C α).prod with hP
  set R := (s.map reflFactor).prod with hR
  have hne : ∀ α ∈ s, z - α ≠ 0 := fun α hα h ↦ hs (sub_eq_zero.1 h ▸ hα)
  have hnorm : ‖R.eval z‖ = ‖P.eval z‖ := by
    rw [hR, hP, eval_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    change (normHom : ℂ →*₀ ℝ) ((s.map _).prod) = (normHom : ℂ →*₀ ℝ) ((s.map _).prod)
    rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun α _ ↦ ?_)
    simpa using norm_eval_reflFactor hz α
  have hP0 : P.eval z ≠ 0 := by
    rw [hP, eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨α, hα, h⟩ := Multiset.mem_map.1 h0
    exact hne α hα (by simpa using h)
  have hlP : z * (P.derivative.eval z / P.eval z) = (s.map fun α ↦ z / (z - α)).sum := by
    rw [hP, eval_derivative_prod_div, Multiset.map_map, ← Multiset.sum_map_mul_left]
    · refine congrArg _ (Multiset.map_congr rfl fun α _ ↦ ?_)
      simp [div_eq_mul_inv]
    · intro f hf
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hf
      simpa using hne α hα
  have hlR : z * (R.derivative.eval z / R.eval z) =
      (s.map fun α ↦ z * ((reflFactor α).derivative.eval z / (reflFactor α).eval z)).sum := by
    rw [hR, eval_derivative_prod_div, Multiset.map_map, ← Multiset.sum_map_mul_left]
    · rfl
    · intro f hf
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hf
      rw [← norm_ne_zero_iff, norm_eval_reflFactor hz, norm_ne_zero_iff]
      exact hne α hα
  have hsum : ‖(s.map fun α ↦ z / (z - α)).sum‖ ≤
      ‖(s.map fun α ↦ z * ((reflFactor α).derivative.eval z / (reflFactor α).eval z)).sum‖ := by
    have hre (f : ℂ → ℂ) : (s.map f).sum.re = (s.map fun α ↦ (f α).re).sum := by
      rw [← Complex.coe_reAddGroupHom, map_multiset_sum, Multiset.map_map]; rfl
    have him (f : ℂ → ℂ) : (s.map f).sum.im = (s.map fun α ↦ (f α).im).sum := by
      rw [← Complex.coe_imAddGroupHom, map_multiset_sum, Multiset.map_map]; rfl
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [Complex.normSq_apply, Complex.normSq_apply, ← sq, ← sq, ← sq, ← sq]
    refine add_le_add (sq_le_sq.2 ?_) (le_of_eq ?_)
    · rw [hre, hre]
      refine le_trans ?_ (le_abs_self _)
      refine le_trans Multiset.abs_sum_le_sum_abs ?_
      rw [Multiset.map_map]
      exact Multiset.sum_map_le_sum_map _ _ fun α hα ↦ (reflFactor_logDeriv hz (hne α hα)).1
    · rw [him, him]
      exact congrArg (fun t ↦ t ^ 2) (congrArg _ (Multiset.map_congr rfl fun α hα ↦
        (reflFactor_logDeriv hz (hne α hα)).2.symm))
  rw [← hlP, ← hlR, norm_mul, norm_mul, hz, one_mul, one_mul, norm_div, norm_div, hnorm] at hsum
  have := (div_le_div_iff_of_pos_right (norm_pos_iff.2 hP0)).1 hsum
  rw [derivative_C_mul, derivative_C_mul, eval_C_mul, eval_C_mul, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

/-- The Mahler measure is monotone in the modulus on the circle. -/
private lemma mahlerMeasure_le_of_norm_eval_le {f g : ℂ[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    {S : Set ℂ} (hS : S.Countable)
    (h : ∀ z : ℂ, ‖z‖ = 1 → z ∉ S → ‖f.eval z‖ ≤ ‖g.eval z‖) :
    f.mahlerMeasure ≤ g.mahlerMeasure := by
  rw [mahlerMeasure_def_of_ne_zero hf, mahlerMeasure_def_of_ne_zero hg]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine intervalIntegral.integral_mono_ae Real.two_pi_pos.le f.intervalIntegrable_mahlerMeasure
    g.intervalIntegrable_mahlerMeasure ?_
  have hc : (circleMap 0 1 ⁻¹' (S ∪ {z | f.IsRoot z})).Countable :=
    (hS.union (finite_setOfPred_isRoot hf).countable).preimage_circleMap 0 one_ne_zero
  filter_upwards [hc.ae_notMem volume] with θ hθ
  rw [mem_preimage, mem_union, not_or] at hθ
  exact Real.log_le_log (norm_pos_iff.2 hθ.2) (h _ (by simp) hθ.1)

/-- **Mahler's inequality** `M(q') ≤ n M(q)` for polynomials of degree at most `n`. -/
theorem mahlerMeasure_derivative_le {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) :
    q.derivative.mahlerMeasure ≤ n * q.mahlerMeasure := by
  rcases Nat.eq_zero_or_pos q.natDegree with hd | hd
  · rw [derivative_of_natDegree_zero hd, mahlerMeasure_zero]
    exact mul_nonneg (Nat.cast_nonneg _) q.mahlerMeasure_nonneg
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hd
  have hsplit : q = C q.leadingCoeff * (q.roots.map fun α ↦ X - C α).prod :=
    (IsAlgClosed.splits q).eq_prod_roots
  set R := C q.leadingCoeff * (q.roots.map reflFactor).prod with hR
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq0
  have h0 : (0 : ℂ[X]) ∉ q.roots.map reflFactor := by
    intro h
    obtain ⟨α, _, h⟩ := Multiset.mem_map.1 h
    have := (norm_leadingCoeff_reflFactor α).2
    simp [h] at this
  have hRdeg : R.natDegree = q.natDegree := by
    rw [hR, natDegree_C_mul hlc, natDegree_multiset_prod _ h0, Multiset.map_map]
    simp [(norm_leadingCoeff_reflFactor _).2,
      (IsAlgClosed.splits q).natDegree_eq_card_roots]
  have hRlc : ‖R.leadingCoeff‖ = q.mahlerMeasure := by
    rw [hR, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_multiset_prod, norm_mul,
      mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Multiset.map_map]
    congr 1
    change (normHom : ℂ →*₀ ℝ) ((q.roots.map _).prod) = _
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun α _ ↦ (norm_leadingCoeff_reflFactor α).1)
  have hRroots : R.rootSet ℂ ⊆ closedBall 0 1 := by
    intro z hz
    rw [mem_rootSet, coe_aeval_eq_eval] at hz
    obtain ⟨_, hz⟩ := hz
    rw [hR, eval_C_mul, mul_eq_zero, or_iff_right hlc, eval_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.map_map] at hz
    obtain ⟨α, _, h⟩ := Multiset.mem_map.1 hz
    simpa using norm_le_one_of_eval_reflFactor_eq_zero h
  have hR'deg : R.derivative.natDegree = q.natDegree - 1 := by
    rw [natDegree_derivative, hRdeg]
  have hR'lc : ‖R.derivative.leadingCoeff‖ = q.natDegree * q.mahlerMeasure := by
    rw [leadingCoeff, hR'deg, coeff_derivative, Nat.sub_add_cancel hd, ← hRdeg, coeff_natDegree,
      norm_mul, hRlc, mul_comm, hRdeg]
    congr 1
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hd, Complex.norm_natCast]
  have hq' : q.derivative ≠ 0 := by
    intro h
    exact hd.ne' (derivative_eq_zero.1 h)
  have hR' : R.derivative ≠ 0 := by
    intro h
    have := derivative_eq_zero.1 h
    omega
  have hle : q.derivative.mahlerMeasure ≤ R.derivative.mahlerMeasure := by
    refine mahlerMeasure_le_of_norm_eval_le hq' hR' q.roots.toFinset.countable_toSet
      fun z hz hzs ↦ ?_
    have := norm_eval_derivative_le_refl q.leadingCoeff q.roots hz (by simpa using hzs)
    rwa [← hsplit] at this
  have hR'M : R.derivative.mahlerMeasure = ‖R.derivative.leadingCoeff‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Multiset.prod_eq_one, mul_one]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    have hz' : z ∈ R.derivative.rootSet ℂ := by
      rw [mem_rootSet, coe_aeval_eq_eval]
      exact ⟨hR', (mem_roots hR').1 hz⟩
    have hRpos : 0 < R.degree := natDegree_pos_iff_degree_pos.1 (hRdeg ▸ hd)
    have := convexHull_min hRroots (convex_closedBall (0 : ℂ) 1)
      (rootSet_derivative_subset_convexHull_rootSet hRpos hz')
    exact max_eq_left (by simpa using this)
  refine hle.trans ?_
  rw [hR'M, hR'lc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) q.mahlerMeasure_nonneg

/-! ## The inequality for `log⁺` -/

/-- The mean of `φ ↦ log |u - a e^{iφ}|`. -/
private lemma integral_log_norm_sub_circleMap {a : ℝ} (ha : 0 < a) (u : ℂ) :
    ∫ φ in (0 : ℝ)..2 * π, Real.log ‖u - circleMap 0 a φ‖ =
      2 * π * (Real.log a + Real.posLog (‖u‖ / a)) := by
  have h := TauCeti.circleAverage_log_norm_sub_const_eq_log_max (a := u) (c := 0) (R := a)
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne',
    zero_sub, norm_neg, abs_of_pos ha] at h
  simp only [norm_sub_rev u]
  rw [h, Real.posLog_eq_log_max_one (by positivity), ← Real.log_mul ha.ne' (by positivity),
    mul_max_of_nonneg _ _ ha.le, mul_one, mul_div_cancel₀ _ ha.ne']

/-- `θ ↦ log⁺ (|U θ| / a)` is continuous. -/
private lemma continuous_posLog_norm_div {U : ℝ → ℂ} (hU : Continuous U) (a : ℝ) :
    Continuous fun θ ↦ Real.posLog (‖U θ‖ / a) :=
  Real.continuous_posLog.comp (hU.norm.div_const a)

/-- `(θ, φ) ↦ log |U θ - a e^{iφ}|` is integrable on the square. -/
private lemma integrable_log_norm_sub_circleMap {U : ℝ → ℂ} (hU : Continuous U) {a : ℝ}
    (ha : 0 < a) :
    Integrable (Function.uncurry fun θ φ : ℝ ↦ Real.log ‖U θ - circleMap 0 a φ‖)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (Ioc 0 (2 * π)))) := by
  have hm : Measurable (Function.uncurry fun θ φ : ℝ ↦ Real.log ‖U θ - circleMap 0 a φ‖) :=
    Real.measurable_log.comp ((hU.comp continuous_fst).sub
      ((continuous_circleMap 0 a).comp continuous_snd)).norm.measurable
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * π))
    hU.continuousOn
  set K := Real.log (1 + a + B) ⊔ 0
  have hsec (θ : ℝ) : IntervalIntegrable
      (fun φ ↦ Real.log ‖U θ - circleMap 0 a φ‖) volume 0 (2 * π) := by
    have : CircleIntegrable (fun z ↦ Real.log ‖U θ - z‖) 0 a :=
      MeromorphicOn.circleIntegrable_log_norm (f := fun z ↦ U θ - z) (by fun_prop)
    exact this
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun θ ↦ (hsec θ).1, ?_⟩
  refine Integrable.of_bound (C := 2 * π * (2 * K) - 2 * π * Real.log a)
    hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hle (φ : ℝ) : ‖Real.log ‖U θ - circleMap 0 a φ‖‖ ≤
      2 * K - Real.log ‖U θ - circleMap 0 a φ‖ := by
    have hK0 : 0 ≤ K := le_sup_right
    have h1 : Real.log ‖U θ - circleMap 0 a φ‖ ≤ K := by
      rcases eq_or_lt_of_le (norm_nonneg (U θ - circleMap 0 a φ)) with h | h
      · rw [← h, Real.log_zero]
        exact hK0
      refine le_trans (Real.log_le_log h ?_) le_sup_left
      refine (norm_sub_le _ _).trans ?_
      rw [norm_circleMap_zero, abs_of_pos ha]
      linarith [hB θ (Ioc_subset_Icc_self hθ)]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hint : IntervalIntegrable (fun φ ↦ 2 * K - Real.log ‖U θ - circleMap 0 a φ‖)
      volume 0 (2 * π) := intervalIntegrable_const.sub (hsec θ)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [Function.uncurry_apply_pair]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le (hsec θ).norm hint
    fun φ _ ↦ hle φ).trans ?_
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hsec θ),
    intervalIntegral.integral_const, integral_log_norm_sub_circleMap ha, smul_eq_mul, sub_zero,
    mul_add]
  have : 0 ≤ 2 * π * Real.posLog (‖U θ‖ / a) :=
    mul_nonneg Real.two_pi_pos.le Real.posLog_nonneg
  linarith

/-- The inequality `∫ log⁺ (|q'| / (n a)) ≤ ∫ log⁺ (|q| / a)`. -/
theorem integral_posLog_derivative_le {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.natDegree ≤ n)
    {a : ℝ} (ha : 0 < a) :
    ∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖q.derivative.eval (Circle.exp θ : ℂ)‖ / (n * a)) ≤
      ∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖q.eval (Circle.exp θ : ℂ)‖ / a) := by
  set Q : ℂ[X] := C (n : ℂ)⁻¹ * (X * q.derivative) with hQ
  set U : ℝ → ℂ := fun θ ↦ Q.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ with hUdef
  set V : ℝ → ℂ := fun θ ↦ q.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ with hVdef
  have hexp : Continuous fun θ : ℝ ↦ (Circle.exp θ : ℂ) :=
    continuous_subtypeVal.comp Circle.exp.continuous
  have hcont (f : ℂ[X]) : Continuous fun θ : ℝ ↦
      f.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ :=
    (f.continuous.comp hexp).mul
      ((hexp.pow n).inv₀ fun θ ↦ pow_ne_zero _ (Circle.coe_ne_zero _))
  have hU : Continuous U := hcont Q
  have hV : Continuous V := hcont q
  have hUn (θ : ℝ) : ‖U θ‖ / a = ‖q.derivative.eval (Circle.exp θ : ℂ)‖ / (n * a) := by
    simp only [hUdef, hQ, eval_mul, eval_C, eval_X, norm_mul, norm_inv, norm_pow,
      Complex.norm_natCast, Circle.norm_coe, one_pow, inv_one, mul_one, one_mul]
    rw [inv_mul_eq_div, div_div]
  have hVn (θ : ℝ) : ‖V θ‖ = ‖q.eval (Circle.exp θ : ℂ)‖ := by simp [hVdef]
  -- the comparison for one `w` of modulus `a`
  have hw (φ : ℝ) (hφ : Q ≠ C (circleMap 0 a φ) * X ^ n) :
      ∫ θ in (0 : ℝ)..2 * π, Real.log ‖U θ - circleMap 0 a φ‖ ≤
        ∫ θ in (0 : ℝ)..2 * π, Real.log ‖V θ - circleMap 0 a φ‖ := by
    set w := circleMap 0 a φ
    set P := q - C w * X ^ n with hP
    have hrel : Q - C w * X ^ n = C (n : ℂ)⁻¹ * (X * P.derivative) := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hXn : (X : ℂ[X]) * X ^ (n - 1) = X ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      have hC : C (n : ℂ)⁻¹ * C (n : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hn0, C_1]
      rw [hP, derivative_sub, derivative_C_mul_X_pow, hQ, C_mul]
      linear_combination (C w * X ^ n) * hC + (C (n : ℂ)⁻¹ * C w * C (n : ℂ)) * hXn
    have hQw : Q - C w * X ^ n ≠ 0 := sub_ne_zero.2 hφ
    have hPdeg : P.natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (max_le hq (natDegree_C_mul_X_pow_le _ _))
    have hM : (Q - C w * X ^ n).mahlerMeasure ≤ P.mahlerMeasure := by
      have hX : (X : ℂ[X]).mahlerMeasure = 1 := by
        simpa using mahlerMeasure_X_sub_C 0
      rw [hrel, mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_const, hX, one_mul, norm_inv,
        Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hn)]
      exact mahlerMeasure_derivative_le hPdeg
    have hlog := Real.log_le_log (mahlerMeasure_pos_of_ne_zero hQw) hM
    rw [← logMahlerMeasure_eq_log_MahlerMeasure, ← logMahlerMeasure_eq_log_MahlerMeasure,
      logMahlerMeasure_def, logMahlerMeasure_def, Real.circleAverage_def,
      Real.circleAverage_def, smul_eq_mul, smul_eq_mul] at hlog
    have hlog' := le_of_mul_le_mul_left hlog (inv_pos.2 Real.two_pi_pos)
    have hval (f : ℂ[X]) (θ : ℝ) :
        ‖f.eval (circleMap 0 1 θ) - w * circleMap 0 1 θ ^ n‖ =
          ‖f.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ - w‖ := by
      have h0 : (Circle.exp θ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
      have : f.eval (Circle.exp θ : ℂ) - w * (Circle.exp θ : ℂ) ^ n =
          (f.eval (Circle.exp θ : ℂ) * ((Circle.exp θ : ℂ) ^ n)⁻¹ - w) *
            (Circle.exp θ : ℂ) ^ n := by
        rw [sub_mul, inv_mul_cancel_right₀ h0]
      rw [circleMap_zero_eq_mul_circleExp, Complex.ofReal_one, one_mul, this, norm_mul, norm_pow,
        Circle.norm_coe, one_pow, mul_one]
    simpa only [hP, eval_sub, eval_mul, eval_C, eval_pow, eval_X, hval] using hlog'
  -- average over `w` and exchange the integrals
  have hIU := integrable_log_norm_sub_circleMap hU ha
  have hIV := integrable_log_norm_sub_circleMap hV ha
  have hcount : {φ : ℝ | Q = C (circleMap 0 a φ) * X ^ n}.Countable := by
    have hsub : {w : ℂ | Q = C w * X ^ n}.Subsingleton := fun w hw w' hw' ↦ by
      have := congrArg (fun f : ℂ[X] ↦ f.coeff n) (hw.symm.trans hw')
      simpa using this
    exact hsub.countable.preimage_circleMap 0 ha.ne'
  have hmono : ∫ φ in Ioc 0 (2 * π), ∫ θ in Ioc 0 (2 * π), Real.log ‖U θ - circleMap 0 a φ‖ ≤
      ∫ φ in Ioc 0 (2 * π), ∫ θ in Ioc 0 (2 * π), Real.log ‖V θ - circleMap 0 a φ‖ := by
    refine integral_mono_ae hIU.integral_prod_right hIV.integral_prod_right ?_
    filter_upwards [ae_restrict_of_ae (hcount.ae_notMem volume)] with φ hφ
    simp only [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact hw φ hφ
  have havg {W : ℝ → ℂ} (hW : Continuous W)
      (hI : Integrable (Function.uncurry fun θ φ : ℝ ↦ Real.log ‖W θ - circleMap 0 a φ‖)
        ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (Ioc 0 (2 * π))))) :
      ∫ φ in Ioc 0 (2 * π), ∫ θ in Ioc 0 (2 * π), Real.log ‖W θ - circleMap 0 a φ‖ =
        2 * π * (2 * π * Real.log a +
          ∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖W θ‖ / a)) := by
    rw [← integral_integral_swap hI, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp only [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_log_norm_sub_circleMap ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const ((continuous_posLog_norm_div hW a).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [havg hU hIU, havg hV hIV] at hmono
  have := le_of_add_le_add_left (le_of_mul_le_mul_left hmono Real.two_pi_pos)
  simpa only [hUn, hVn] using this

/-! ## Theorem 4 -/

/-- `u ^ p = p² ∫₀^∞ a^{p-1} log⁺ (u / a) da`. -/
private lemma lintegral_rpow_mul_posLog {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (p ^ 2 * a ^ (p - 1) * Real.posLog (u / a)) =
      ENNReal.ofReal (u ^ p) := by
  have hzero : ∀ a, u ≤ a → 0 < a → Real.posLog (u / a) = 0 := fun a hua ha ↦ by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (by positivity), div_le_one ha]
    exact hua
  rcases hu.eq_or_lt with rfl | hu
  · simp [Real.zero_rpow hp.ne']
  have hlog : ∀ a ∈ Ioc 0 u, Real.posLog (u / a) = Real.log u - Real.log a := fun a ha ↦ by
    rw [Real.posLog_eq_log, Real.log_div hu.ne' ha.1.ne']
    rw [abs_of_pos (div_pos hu ha.1), one_le_div ha.1]
    exact ha.2
  set F : ℝ → ℝ := fun a ↦ a ^ p * (1 + p * Real.log u) - p * (Real.log a * a ^ p) with hF
  set f : ℝ → ℝ := fun a ↦ p ^ 2 * a ^ (p - 1) * (Real.log u - Real.log a) with hf
  have hderiv : ∀ a ∈ Ioo 0 u, HasDerivAt F (f a) a := fun a ha ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * a ^ (p - 1)) a :=
      Real.hasDerivAt_rpow_const (Or.inl ha.1.ne')
    have h2 := (h1.mul_const (1 + p * Real.log u)).sub
      (((Real.hasDerivAt_log ha.1.ne').mul h1).const_mul p)
    refine h2.congr_deriv ?_
    have e : a⁻¹ * a ^ p = a ^ (p - 1) := by
      rw [Real.rpow_sub_one ha.1.ne', div_eq_inv_mul]
    rw [e, hf]
    ring
  have hcont : ContinuousOn F (Icc 0 u) := by
    have h1 : Continuous fun x : ℝ ↦ x ^ p := Real.continuous_rpow_const hp.le
    refine (h1.mul continuous_const).continuousOn.sub (continuousOn_const.mul fun x hx ↦ ?_)
    rcases hx.1.eq_or_lt with rfl | hx0
    · have h2 : ContinuousWithinAt (fun x ↦ Real.log x * x ^ p) (Ioi 0) 0 := by
        have := tendsto_log_mul_rpow_nhdsGT_zero hp
        simpa [ContinuousWithinAt, Real.zero_rpow hp.ne'] using this
      exact (continuousWithinAt_Ioi_iff_Ici.1 h2).mono Icc_subset_Ici_self
    · exact ((Real.continuousAt_log hx0.ne').mul h1.continuousAt).continuousWithinAt
  have hnonneg : ∀ a ∈ Ioo 0 u, 0 ≤ f a := fun a ha ↦
    mul_nonneg (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha.1.le _))
      (sub_nonneg.2 (Real.log_le_log ha.1 ha.2.le))
  have hint : IntegrableOn f (Ioc 0 u) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnonneg
  have hftc : ∫ a in (0 : ℝ)..u, f a = u ^ p := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).2 hint)]
    simp only [hF, Real.zero_rpow hp.ne']
    ring
  rw [← Ioc_union_Ioi_eq_Ioi hu.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    setLIntegral_eq_zero measurableSet_Ioi, add_zero]
  swap
  · intro a ha
    simp [hzero a (le_of_lt ha) (hu.trans ha)]
  rw [← hftc, intervalIntegral.integral_of_le hu.le, ofReal_integral_eq_lintegral_ofReal hint]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun a ha ↦ ?_
    simp only [hf, hlog a ha]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact mul_nonneg (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha.1.le _))
      (sub_nonneg.2 (Real.log_le_log ha.1 ha.2))

/-- If the integrals of `log⁺ (A / a)` are dominated by those of `log⁺ (B / a)` for all `a > 0`,
then `∫ A ^ p ≤ ∫ B ^ p`. -/
private lemma integral_rpow_le_of_posLog {p s t : ℝ} (hp : 0 < p) (hst : s ≤ t) {A B : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hA0 : ∀ θ, 0 ≤ A θ) (hB0 : ∀ θ, 0 ≤ B θ)
    (h : ∀ a, 0 < a → ∫ θ in s..t, Real.posLog (A θ / a) ≤
      ∫ θ in s..t, Real.posLog (B θ / a)) :
    ∫ θ in s..t, A θ ^ p ≤ ∫ θ in s..t, B θ ^ p := by
  have key : ∀ D : ℝ → ℝ, Continuous D → (∀ θ, 0 ≤ D θ) →
      ENNReal.ofReal (∫ θ in s..t, D θ ^ p) =
        ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (p ^ 2 * a ^ (p - 1)) *
          ENNReal.ofReal (∫ θ in s..t, Real.posLog (D θ / a)) := by
    intro D hD hD0
    have hofReal : ∀ g : ℝ → ℝ, Continuous g → (∀ θ, 0 ≤ g θ) →
        ENNReal.ofReal (∫ θ in s..t, g θ) = ∫⁻ θ in Ioc s t, ENNReal.ofReal (g θ) := by
      intro g hg hg0
      rw [intervalIntegral.integral_of_le hst,
        ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Ioc) (ae_of_all _ hg0)]
    rw [hofReal _ (hD.rpow_const fun _ ↦ Or.inr hp.le) fun θ ↦ Real.rpow_nonneg (hD0 θ) _]
    simp only [← lintegral_rpow_mul_posLog hp (hD0 _)]
    rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
      have hc : 0 ≤ p ^ 2 * a ^ (p - 1) := mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha.le _)
      simp only [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hofReal (fun θ ↦ Real.posLog (D θ / a))
          (Real.continuous_posLog.comp (hD.div_const a)) fun _ ↦ Real.posLog_nonneg]
    · refine Measurable.aemeasurable (Measurable.ennreal_ofReal ?_)
      exact (measurable_const.mul (measurable_snd.pow_const _)).mul
        (Real.continuous_posLog.measurable.comp
          ((hD.measurable.comp measurable_fst).div measurable_snd))
  have hle : ENNReal.ofReal (∫ θ in s..t, A θ ^ p) ≤
      ENNReal.ofReal (∫ θ in s..t, B θ ^ p) := by
    rw [key A hA hA0, key B hB hB0]
    exact setLIntegral_mono' measurableSet_Ioi fun a ha ↦
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (h a ha)) _
  exact (ENNReal.ofReal_le_ofReal_iff
    (intervalIntegral.integral_nonneg hst fun θ _ ↦ Real.rpow_nonneg (hB0 θ) _)).1 hle

/-- **Theorem 4** (Bernstein, Zygmund; Arestov for `p < 1`), `0 < p < ∞`: `‖q'‖_p ≤ n ‖q‖_p` for the
polynomials `q` of degree at most `n`. -/
theorem theorem4 (hp : 0 < p) {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) :
    circlePow p (q.derivative.eval ·) ≤ (n : ℝ) ^ p * circlePow p (q.eval ·) := by
  unfold circlePow
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [derivative_of_natDegree_zero (Nat.le_zero.1 hq)]
    simp [Real.zero_rpow hp.ne']
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : Continuous fun θ : ℝ ↦ (Circle.exp θ : ℂ) :=
    continuous_subtypeVal.comp Circle.exp.continuous
  have h := integral_rpow_le_of_posLog hp Real.two_pi_pos.le
    (A := fun θ ↦ ‖q.derivative.eval (Circle.exp θ : ℂ)‖ / n)
    (B := fun θ ↦ ‖q.eval (Circle.exp θ : ℂ)‖)
    ((q.derivative.continuous.comp hexp).norm.div_const _) (q.continuous.comp hexp).norm
    (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _) fun a ha ↦ by
      simpa only [div_div] using integral_posLog_derivative_le hn hq ha
  simp only [Real.div_rpow (norm_nonneg _) hn0.le] at h
  rwa [intervalIntegral.integral_div, div_le_iff₀' (Real.rpow_pos_of_pos hn0 _)] at h

/-- **Theorem 4** (Bernstein), `p = ∞`. -/
theorem theorem4_sup {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {M : ℝ}
    (hM : ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤ M) (z : Circle) :
    ‖q.derivative.eval (z : ℂ)‖ ≤ n * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [derivative_of_natDegree_zero (Nat.le_zero.1 hq)]
    simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have hexp : Continuous fun θ : ℝ ↦ (Circle.exp θ : ℂ) :=
    continuous_subtypeVal.comp Circle.exp.continuous
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Icc (0 : ℝ) (2 * π), Circle.exp θ = z := by
    refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg z), ?_, ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg z)
      rw [zero_add] at this
      exact Ico_subset_Icc_self this
    · rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]
  have key : ∀ a, 0 < a → M ≤ a →
      ‖q.derivative.eval (Circle.exp θ : ℂ)‖ ≤ n * a := by
    intro a ha hMa
    have hna : 0 < n * a := mul_pos hn0 ha
    have hzero : ∫ t in (0 : ℝ)..2 * π, Real.posLog (‖q.eval (Circle.exp t : ℂ)‖ / a) = 0 := by
      have (t : ℝ) : Real.posLog (‖q.eval (Circle.exp t : ℂ)‖ / a) = 0 := by
        rw [Real.posLog_eq_zero_iff, abs_of_nonneg (by positivity), div_le_one ha]
        exact (hM _).trans hMa
      simp only [this, intervalIntegral.integral_zero]
    have hle := (integral_posLog_derivative_le hn hq ha).trans_eq hzero
    by_contra hlt
    rw [not_le] at hlt
    refine hle.not_gt (intervalIntegral.integral_pos Real.two_pi_pos
      (continuous_posLog_norm_div (q.derivative.continuous.comp hexp) _).continuousOn
      (fun _ _ ↦ Real.posLog_nonneg) ⟨θ, hθ, ?_⟩)
    have h1 : 1 < ‖q.derivative.eval (Circle.exp θ : ℂ)‖ / (n * a) := (one_lt_div hna).2 hlt
    rw [Real.posLog_eq_log (by rw [abs_of_pos (one_pos.trans h1)]; exact h1.le)]
    exact Real.log_pos h1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := key (M + ε / n) (by positivity) (le_add_of_nonneg_right (by positivity))
  rwa [mul_add, mul_div_cancel₀ _ hn0.ne'] at h

end MZ
