/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Complex.RealIdentity
public import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Zeros of functions of exponential type (M14)

Jensen's formula: a nonzero function of exponential type `π t`, bounded on `ℝ`, cannot vanish on a
sequence at bounded distance from the lattice `ℤ / D`, `D > t`.

Copied from the formalization of J. Ortega-Cerdà, *Densities and harmonic measure* (MR2277823,
commit `0331df1a`, Apache-2.0): `DensitiesHarmonicMeasure/Holomorphic.lean` and the first half of
`DensitiesHarmonicMeasure/Bernstein.lean`. See `VENDORED.md`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace MZ

variable {t D : ℝ} {f : ℂ → ℂ}

/-- Jensen's formula, as an inequality for a finite set `Z` of zeros in the disc `|z| ≤ r`:
`∑_{u ∈ Z} log (r / |u|) + log |f(0)|` is at most the mean of `log |f|` on the circle `|z| = r`. -/
theorem sum_log_add_le_circleAverage {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h0 : f 0 ≠ 0) (Z : Finset ℂ)
    (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖u‖ ≤ r) :
    ∑ u ∈ Z, Real.log (r / ‖u‖) + Real.log ‖f 0‖ ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 r := by
  rw [← abs_of_pos hr] at hf
  rw [hf.circleAverage_log_norm h0]
  simp only [zero_sub, norm_neg, ← div_eq_mul_inv]
  set D := MeromorphicOn.divisor f (closedBall (0 : ℂ) |r|)
  have hlog : ∀ u : ℂ, ‖u‖ ≤ r → 0 ≤ Real.log (r / ‖u‖) := fun u hu ↦ by
    rcases (norm_nonneg u).eq_or_lt with h | h
    · simp [← h]
    · exact Real.log_nonneg ((one_le_div h).2 hu)
  have hterm : ∀ u, 0 ≤ (D u : ℝ) * Real.log (r / ‖u‖) := fun u ↦ by
    by_cases hu : u ∈ closedBall (0 : ℂ) |r|
    · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u) (hlog u ?_)
      rwa [mem_closedBall_zero_iff, abs_of_pos hr] at hu
    · simp [D, hu]
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hsupp : (Function.support fun u ↦ (D u : ℝ) * Real.log (r / ‖u‖)) ⊆ hfin.toFinset :=
    fun u hu ↦ hfin.mem_toFinset.2 fun h ↦ hu (by simp [h])
  have hD : ∀ u ∈ Z, 1 ≤ D u := fun u hu ↦
    hf.one_le_divisor_of_eq_zero (convex_closedBall _ _).isPreconnected
      ⟨0, mem_closedBall_self (abs_nonneg r), h0⟩
      (by rw [mem_closedBall_zero_iff, abs_of_pos hr]; exact (hZ u hu).2) (hZ u hu).1
  have hsub : Z ⊆ hfin.toFinset := fun u hu ↦
    hfin.mem_toFinset.2 fun h ↦ absurd (h ▸ hD u hu) (by norm_num)
  gcongr
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine le_trans (Finset.sum_le_sum fun u hu ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hterm u)
  exact le_mul_of_one_le_left (hlog u (hZ u hu).2) (mod_cast hD u hu)

/-! ## The common lemma: Jensen's formula -/

/-- An upper bound in Stirling's formula: `log n! ≤ n log n - n + log n + 1`. -/
private theorem log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial) ≤ n * Real.log n - n + Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have h := Real.one_sub_inv_le_log_of_pos (x := (n + 1) / n) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    rw [Nat.factorial_succ]; push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : (n + 1 : ℝ) * (1 - ((n + 1) / n : ℝ)⁻¹) = 1 := by field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ n + 1)
    rw [h2] at h3
    nlinarith

/-- `∑ log (j + 1 + q)` over `j < J` as a difference of logarithms of factorials. -/
private theorem sum_log_add_eq (q J : ℕ) :
    ∑ j ∈ Finset.range J, Real.log (j + 1 + q) =
      Real.log ((J + q).factorial) - Real.log (q.factorial) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, show J + 1 + q = (J + q) + 1 by ring, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    ring_nf

/-- The sum of `log ((J + q) / (j + 1 + q))` over `j < J` is `J` up to a logarithm. -/
private theorem sum_log_quotient_ge (q J : ℕ) (hJ : 1 ≤ J) :
    (J : ℝ) - (q + 1) * Real.log (J + q) - 1 ≤
      ∑ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) := by
  have h1 : ∑ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) =
      J * Real.log (J + q) - ∑ j ∈ Finset.range J, Real.log (j + 1 + q) := by
    have h : ∀ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) =
        Real.log (J + q) - Real.log (j + 1 + q) := fun j _ ↦ by
      have : (0 : ℝ) < J := by exact_mod_cast hJ
      rw [Real.log_div (by positivity) (by positivity)]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
    simp
  have h2 := log_factorial_le (J + q) (by omega)
  have h3 : 0 ≤ Real.log (q.factorial) :=
    Real.log_nonneg (by exact_mod_cast q.factorial_pos)
  rw [h1, sum_log_add_eq]
  push_cast at h2 ⊢
  linarith

/-- The integral of `|sin|` over a period. -/
private theorem integral_abs_sin : ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.sin θ| = 4 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ ↦ |Real.sin θ|) volume a b := fun a b ↦
    Real.continuous_sin.abs.intervalIntegrable a b
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.sin) fun θ hθ ↦ ?_, integral_sin]
    · norm_num
    rw [uIcc_of_le Real.pi_nonneg] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  have h2 : ∫ θ in Real.pi..2 * Real.pi, |Real.sin θ| = 2 := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
      (fun θ ↦ |Real.sin θ|) Real.pi
    simp only [Real.sin_add_pi, abs_neg, zero_add] at h
    rw [two_mul, ← h, h1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi _ _), h1, h2]
  norm_num

/-- The mean of `a + b |Im z|` on a circle centred at the origin. -/
private theorem circleAverage_add_mul_abs_im {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) :
    Real.circleAverage (fun z : ℂ ↦ a + b * |z.im|) 0 R = a + b * (2 * R / Real.pi) := by
  have h : ∀ θ : ℝ, |(circleMap 0 R θ).im| = R * |Real.sin θ| := fun θ ↦ by
    simp [circleMap, exp_ofReal_mul_I_im, abs_mul, abs_of_nonneg hR]
  rw [Real.circleAverage_def]
  simp only [h, smul_eq_mul]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (((Real.continuous_sin.abs.const_mul R).const_mul b).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_abs_sin, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp
  ring

/-- Jensen's formula, as an inequality for a finite set of zeros of a function of exponential
type. -/
private theorem sum_log_le_of_zeros {t M R : ℝ} (ht : 0 ≤ t) (hR : 0 < R)
    (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (hM1 : 1 ≤ M)
    (hM : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|))
    (T : Finset ℂ) (hT : ∀ u ∈ T, f u = 0 ∧ ‖u‖ ≤ R) :
    ∑ u ∈ T, Real.log (R / ‖u‖) + Real.log ‖f 0‖ ≤ Real.log M + 2 * t * R := by
  have hsum := sum_log_add_le_circleAverage hR (fun z _ ↦ hf.analyticAt z) h0 T hT
  have havg : Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R ≤ Real.log M + 2 * t * R := by
    have hle : Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R ≤
        Real.circleAverage (fun z : ℂ ↦ Real.log M + Real.pi * t * |z.im|) 0 R := by
      refine Real.circleAverage_mono
        (MeromorphicOn.circleIntegrable_log_norm fun z _ ↦ (hf.analyticAt z).meromorphicAt)
        (Continuous.continuousOn (by fun_prop)).circleIntegrable' fun z _ ↦ ?_
      have hpos : 0 ≤ Real.log M + Real.pi * t * |z.im| :=
        add_nonneg (Real.log_nonneg hM1) (by positivity)
      rcases eq_or_ne (f z) 0 with hz | hz
      · simpa [hz] using hpos
      refine (Real.log_le_log (norm_pos_iff.2 hz) (hM z)).trans_eq ?_
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
    rw [circleAverage_add_mul_abs_im hR.le] at hle
    refine hle.trans_eq ?_
    field_simp
  linarith

/-- The common lemma: a function of exponential type `π t`, bounded on `ℝ`, whose zeros can be
enumerated with `|ζ_j| ≤ (j + 1) / (2 D) + C` has `D ≤ t`. -/
private theorem le_of_forall_exists_zeros {t D C M : ℝ} (ht : 0 ≤ t) (hD : 0 < D) (hC : 0 ≤ C)
    (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (hM : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|))
    (hz : ∀ J : ℕ, ∃ ζ : ℕ → ℂ, InjOn ζ (Iio J) ∧
      ∀ j < J, f (ζ j) = 0 ∧ ‖ζ j‖ ≤ (j + 1) / (2 * D) + C) : D ≤ t := by
  by_contra! htD
  set q : ℕ := ⌈2 * D * C⌉₊
  have hqC : 2 * D * C ≤ q := Nat.le_ceil _
  set K : ℝ := Real.log (max M 1) + 2 * t * C - Real.log ‖f 0‖ + 1 with hK
  have key : ∀ J : ℕ, 1 ≤ J → (1 - t / D) * J ≤ (q + 1) * Real.log (J + q) + K := by
    intro J hJ
    have : (0 : ℝ) < J := by exact_mod_cast hJ
    obtain ⟨ζ, hinj, hζ⟩ := hz J
    set R : ℝ := J / (2 * D) + C with hR
    have hRpos : 0 < R := by positivity
    have hinj' : InjOn ζ (Finset.range J) := by rwa [Finset.coe_range]
    have hsum := sum_log_le_of_zeros (M := max M 1) ht hRpos hf h0 (le_max_right _ _)
      (fun z ↦ (hM z).trans (by gcongr; exact le_max_left _ _))
      ((Finset.range J).image ζ) (by
        intro u hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
        rw [Finset.mem_range] at hj
        refine ⟨(hζ j hj).1, (hζ j hj).2.trans ?_⟩
        have : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
        rw [hR]
        gcongr)
    rw [Finset.sum_image hinj'] at hsum
    have hlow : ∑ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) ≤
        ∑ j ∈ Finset.range J, Real.log (R / ‖ζ j‖) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hζ0 : ζ j ≠ 0 := fun h ↦ h0 (h ▸ (hζ j hj).1)
      have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
      refine Real.log_le_log (by positivity) ?_
      have h1 : ((J : ℝ) + q) / (j + 1 + q) ≤ (J + 2 * D * C) / (j + 1 + 2 * D * C) := by
        have : 0 ≤ 2 * D * C := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hqC (sub_nonneg.2 hjJ)]
      have h2 : (J + 2 * D * C) / (j + 1 + 2 * D * C) = R / ((j + 1) / (2 * D) + C) := by
        rw [hR]
        field_simp
      exact h1.trans (h2.trans_le
        (div_le_div_of_nonneg_left hRpos.le (norm_pos_iff.2 hζ0) (hζ j hj).2))
    have h3 := sum_log_quotient_ge q J hJ
    have h4 : 2 * t * R = t / D * J + 2 * t * C := by
      rw [hR]
      field_simp
    rw [hK]
    linarith
  have hc : 0 < 1 - t / D := by
    rw [sub_pos, div_lt_one hD]
    exact htD
  have hlim : Tendsto (fun J : ℕ ↦ (J : ℝ) + q) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hε : 0 < (1 - t / D) / (2 * (q + 1)) := by positivity
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto hlim).def hε
  have hbig : ∀ᶠ J : ℕ in atTop, (1 - t / D) * q / 2 + K < (1 - t / D) / 2 * J :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc)).eventually_gt_atTop _
  obtain ⟨J, hJlog, hJbig, hJ1⟩ := (hlog.and (hbig.and (eventually_ge_atTop 1))).exists
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  simp only [Function.comp, id_eq, Real.norm_eq_abs] at hJlog
  rw [abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_nonneg (show (0 : ℝ) ≤ J + q by linarith)] at hJlog
  have h5 := mul_le_mul_of_nonneg_left hJlog (show (0 : ℝ) ≤ q + 1 by linarith)
  have h6 : (q + 1) * ((1 - t / D) / (2 * (q + 1)) * (J + q)) =
      (1 - t / D) / 2 * J + (1 - t / D) * q / 2 := by
    field_simp
  have := key J hJ1
  linarith

/-- A non-zero entire function does not vanish identically on the real line. -/
private theorem exists_ofReal_ne_zero (hf : Differentiable ℂ f) (h : f ≠ 0) :
    ∃ x : ℝ, f x ≠ 0 := by
  by_contra! hx
  exact h (eqOn_univ f 0 |>.1 (hf.differentiableOn.eqOn_of_frequently_ofReal_eq
    (differentiableOn_const 0) isOpen_univ isPreconnected_univ (mem_univ ((0 : ℝ) : ℂ))
    (.of_forall hx)))

/-! ## Zeros near a lattice -/

/-- A function of exponential type `π t`, bounded on `ℝ`, that vanishes on an injective sequence at
bounded distance from the lattice `ℤ / D`, `D > t`, is zero. -/
theorem eq_zero_of_forall_perturbed_lattice {L M : ℝ} (ht : 0 ≤ t) (htD : t < D)
    (hf : Differentiable ℂ f) (hM : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|))
    {γ : ℤ → ℝ} (hinj : Function.Injective γ) (hγ : ∀ k, |γ k - k / D| ≤ L)
    (h0 : ∀ k, f (γ k) = 0) : f = 0 := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := exists_ofReal_ne_zero hf hne
  have hD : 0 < D := ht.trans_lt htD
  have hL : 0 ≤ L := (abs_nonneg _).trans (hγ 0)
  set e : ℕ → ℤ := fun j ↦ if j % 2 = 0 then -((j / 2 : ℕ) : ℤ) else (((j + 1) / 2 : ℕ) : ℤ)
    with he
  have heinj : Function.Injective e := fun a b hab ↦ by
    simp only [he] at hab
    split_ifs at hab <;> omega
  have heabs : ∀ j : ℕ, |((e j : ℤ) : ℝ)| ≤ (j + 1) / 2 := fun j ↦ by
    have h : 2 * |e j| ≤ (j : ℤ) + 1 := by
      simp only [he]
      split_ifs <;> rcases abs_cases (-((j / 2 : ℕ) : ℤ)) <;>
        rcases abs_cases (((j + 1) / 2 : ℕ) : ℤ) <;> omega
    have h' : (2 : ℝ) * |((e j : ℤ) : ℝ)| ≤ (j : ℝ) + 1 := by exact_mod_cast h
    linarith
  refine htD.not_ge (le_of_forall_exists_zeros (f := fun z ↦ f (z + x₀)) (C := L + |x₀|)
    (M := M) ht hD (by positivity) (hf.comp (differentiable_id.add_const _))
    (by simpa using hx₀) (fun z ↦ by simpa using hM (z + x₀)) fun J ↦
      ⟨fun j ↦ ((γ (e j) - x₀ : ℝ) : ℂ), fun a _ b _ hab ↦ ?_, fun j _ ↦ ⟨?_, ?_⟩⟩)
  · exact heinj (hinj (sub_left_injective (ofReal_injective hab)))
  · simp [h0]
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := hγ (e j)
    have h2 : |((e j : ℤ) : ℝ) / D| ≤ (j + 1) / (2 * D) := by
      rw [abs_div, abs_of_pos hD, ← div_div]
      gcongr
      exact heabs j
    have h3 := abs_sub (γ (e j)) x₀
    have h4 := abs_sub_abs_le_abs_sub (γ (e j)) (((e j : ℤ) : ℝ) / D)
    linarith

end MZ
