/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.WeakLimits
public import TauCeti.Analysis.Complex.Liouville
public import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# From polynomials to the Bernstein class (M13)

If `𝒵` is a Marcinkiewicz-Zygmund family for `L^∞`, all its weak limits are uniqueness sets for the
Bernstein class.

## Implementation notes

The paper refers to Beurling's argument ("with the same arguments as in [1]"), which goes
through the stability of sampling sets. The proof here is a direct one instead:

* a function of the Bernstein class that decays like `1 / x²` is periodized, and the periodization
  is a polynomial (`MemBernstein.exists_polynomial`), to which the inequality of the family
  applies;
* the decay is then weakened with the Fejér kernel (`fejer`, built from `dslope sin 0`);
* uniqueness follows from the relative density of the weak limit, the divergence of
  `∑ 1 / |x - λ|`, and the functions `∑ c_λ f(w) / (w - λ)`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set Complex
open scoped ENNReal Real Topology

namespace MZ

variable {Z : TriangularFamily} {f h : ℂ → ℂ} {Λ : Set ℝ}

/-- `|f(z)| ≤ M e^{π |Im z|}` for the functions of the Bernstein class bounded by `M` on `ℝ`. -/
theorem MemBernstein.norm_le (hf : MemBernstein f) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) :
    ‖f z‖ ≤ M * Real.exp (π * |z.im|) :=
  TauCeti.PhragmenLindelof.norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp
    hf.differentiable hf.exponentialType hM z

/-- An entire function with `|f(z)| ≤ M e^{π |Im z|}` belongs to the Bernstein class. -/
theorem memBernstein_of_norm_le (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M * Real.exp (π * |z.im|)) : MemBernstein f := by
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hM 0)
  refine ⟨hf, fun ε hε ↦ ⟨M, fun z ↦ (hM z).trans ?_⟩, ⟨M, fun x ↦ by simpa using hM x⟩⟩
  gcongr
  · linarith
  · exact abs_im_le_norm z

/-- A function of the Bernstein class that decays like `1 / x²` on `ℝ` decays like `1 / |z|²`
in the plane, up to the exponential factor. -/
private theorem one_add_sq_mul_norm_le (hh : MemBernstein h) {A : ℝ}
    (hA : ∀ x : ℝ, (1 + x ^ 2) * ‖h x‖ ≤ A) (w : ℂ) :
    (1 + ‖w‖ ^ 2) * ‖h w‖ ≤ 2 * A * Real.exp (π * |w.im|) := by
  have h1 : ∀ x : ℝ, ‖h x‖ ≤ A := fun x ↦ by
    nlinarith [hA x, mul_nonneg (sq_nonneg x) (norm_nonneg (h x))]
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (h1 0)
  have hb : ∀ z, ‖h z‖ ≤ A * Real.exp (π * |z.im|) := fun z ↦ hh.norm_le h1 z
  have h2 : MemBernstein (fun z ↦ z ^ 2 * h z) := by
    refine ⟨(differentiable_id.pow 2).mul hh.differentiable, fun ε hε ↦ ⟨2 / ε ^ 2 * A, fun z ↦ ?_⟩,
      ⟨A, fun x ↦ ?_⟩⟩
    · have hz : ‖z‖ ^ 2 ≤ 2 / ε ^ 2 * Real.exp (ε * ‖z‖) := by
        have := Real.quadratic_le_exp_of_nonneg (mul_nonneg hε.le (norm_nonneg z))
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε 2)]
        nlinarith [mul_nonneg hε.le (norm_nonneg z)]
      have hz' : ‖h z‖ ≤ A * Real.exp (π * ‖z‖) := by
        refine (hb z).trans ?_
        gcongr
        exact abs_im_le_norm z
      rw [norm_mul, norm_pow]
      refine (mul_le_mul hz hz' (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [add_mul, Real.exp_add]
      ring
    · rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [hA x, norm_nonneg (h x)]
  have h3 := h2.norm_le (M := A) (fun x ↦ by
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [hA x, norm_nonneg (h x)]) w
  rw [norm_mul, norm_pow] at h3
  linarith [hb w]

/-- `∑_{k ∈ ℤ} 1 / (1 + k²)` converges. -/
private theorem summable_one_div_one_add_sq :
    Summable (fun k : ℤ ↦ 1 / (1 + (k : ℝ) ^ 2)) := by
  have h2 : Summable (fun k : ℤ ↦ 1 / (k : ℝ) ^ 2 + if k = 0 then 1 else 0) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).add (hasSum_ite_eq 0 1).summable
  refine h2.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    rw [ite_eq_right hk, add_zero]
    exact one_div_le_one_div_of_le this (by linarith)

/-- A bound for the translates of `1 / (1 + x²)` by multiples of `n`. -/
private theorem one_div_one_add_add_sq_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (k : ℤ) :
    1 / (1 + (x + n * k) ^ 2) ≤ 2 * (1 + x ^ 2) * (1 / (1 + (k : ℝ) ^ 2)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (k : ℝ) ^ 2 ≤ (n * k) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hn')
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith [sq_nonneg (x + n * k + x), mul_nonneg (sq_nonneg x) (sq_nonneg (x + n * k))]

/-- The periodized function of the proof of `MemBernstein.exists_polynomial`. -/
private def periodized (h : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  ∑' k : ℤ, Complex.exp (π * (w + n * k) * I) * h (w + n * k)

/-- The terms of the periodization are bounded by those of a convergent series. -/
private theorem norm_periodized_term_le (hh : MemBernstein h) {A : ℝ}
    (hA : ∀ x : ℝ, (1 + x ^ 2) * ‖h x‖ ≤ A) {n : ℕ} (hn : 1 ≤ n) (w : ℂ) (k : ℤ) :
    ‖Complex.exp (π * (w + n * k) * I) * h (w + n * k)‖ ≤
      Real.exp (π * |w.im| - π * w.im) * (2 * A) * (2 * (1 + w.re ^ 2)) *
        (1 / (1 + (k : ℝ) ^ 2)) := by
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA 0)
  have him : (w + n * k).im = w.im := by simp
  have hre : (w + n * k).re = w.re + n * k := by simp
  have h1 := one_add_sq_mul_norm_le hh hA (w + n * k)
  rw [him] at h1
  have h2 : 1 + (w.re + n * k) ^ 2 ≤ 1 + ‖w + n * k‖ ^ 2 := by
    rw [← hre, ← sq_abs (w + n * k).re]
    gcongr
    exact abs_re_le_norm _
  have h3 : ‖h (w + n * k)‖ ≤
      2 * A * Real.exp (π * |w.im|) * (1 / (1 + (w.re + n * k) ^ 2)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
  have h4 : ‖Complex.exp (π * (w + n * k) * I)‖ = Real.exp (-(π * w.im)) := by
    rw [Complex.norm_exp]
    simp
  rw [norm_mul, h4, sub_eq_neg_add, Real.exp_add]
  calc Real.exp (-(π * w.im)) * ‖h (w + n * k)‖
      ≤ Real.exp (-(π * w.im)) * (2 * A * Real.exp (π * |w.im|) *
          (2 * (1 + w.re ^ 2) * (1 / (1 + (k : ℝ) ^ 2)))) := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_left (one_div_one_add_add_sq_le hn _ _)
          (by positivity))
    _ = _ := by ring

/-- The periodization converges. -/
private theorem summable_periodized (hh : MemBernstein h) {A : ℝ}
    (hA : ∀ x : ℝ, (1 + x ^ 2) * ‖h x‖ ≤ A) {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    Summable (fun k : ℤ ↦ Complex.exp (π * (w + n * k) * I) * h (w + n * k)) :=
  Summable.of_norm_bounded (summable_one_div_one_add_sq.mul_left _)
    (norm_periodized_term_le hh hA hn w)

/-- The periodization is entire. -/
private theorem differentiable_periodized (hh : MemBernstein h) {A : ℝ}
    (hA : ∀ x : ℝ, (1 + x ^ 2) * ‖h x‖ ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℂ (periodized h n) := by
  intro w
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA 0)
  set R : ℝ := ‖w‖ + 1
  have hd : DifferentiableOn ℂ (periodized h n) (ball 0 R) := by
    refine differentiableOn_tsum_of_summable_norm (summable_one_div_one_add_sq.mul_left
      (Real.exp (2 * π * R) * (2 * A) * (2 * (1 + R ^ 2)))) (fun k ↦ ?_) isOpen_ball
      fun k z hz ↦ (norm_periodized_term_le hh hA hn z k).trans ?_
    · have := hh.differentiable
      exact Differentiable.differentiableOn (by fun_prop)
    · rw [mem_ball_zero_iff] at hz
      have hre : |z.re| ≤ R := (abs_re_le_norm z).trans hz.le
      have him : |z.im| ≤ R := (abs_im_le_norm z).trans hz.le
      gcongr ?_ * _
      refine mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
        ?_ (by positivity) (by positivity)
      · nlinarith [mul_le_mul_of_nonneg_left him Real.pi_pos.le,
          mul_le_mul_of_nonneg_left ((neg_le_abs z.im).trans him) Real.pi_pos.le]
      · nlinarith [sq_le_sq' (abs_le.mp hre).1 (abs_le.mp hre).2]
  refine hd.differentiableAt (isOpen_ball.mem_nhds ?_)
  rw [mem_ball_zero_iff]
  exact lt_add_one _

/-- The periodization has period `n`. -/
private theorem periodic_periodized (h : ℂ → ℂ) (n : ℕ) :
    Function.Periodic (periodized h n) ((n : ℝ) : ℂ) := by
  intro w
  unfold periodized
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun k : ℤ ↦ Complex.exp (π * (w + n * k) * I) * h (w + n * k))]
  refine tsum_congr fun k ↦ ?_
  have : w + ((n : ℝ) : ℂ) + n * k = w + n * ((Equiv.addRight (1 : ℤ)) k : ℤ) := by
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one, ofReal_natCast]
    ring
  rw [this]

/-- The growth of the periodization. -/
private theorem exists_norm_periodized_le (hh : MemBernstein h) {A : ℝ}
    (hA : ∀ x : ℝ, (1 + x ^ 2) * ‖h x‖ ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ w : ℂ, ‖periodized h n w‖ ≤ K * Real.exp (π * |w.im| - π * w.im) := by
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA 0)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set T : ℝ := ∑' k : ℤ, 1 / (1 + (k : ℝ) ^ 2)
  have : 0 ≤ T := tsum_nonneg fun k ↦ by positivity
  refine ⟨2 * A * (2 * (1 + (n : ℝ) ^ 2)) * T, fun w ↦ ?_⟩
  set m : ℤ := ⌊w.re / n⌋
  set v : ℂ := w - m * ((n : ℝ) : ℂ) with hv
  have hper : periodized h n v = periodized h n w :=
    (periodic_periodized h n).sub_int_mul_eq m
  have him : v.im = w.im := by simp [hv]
  have hre : v.re = w.re - m * n := by simp [hv]
  have h1 : (m : ℝ) * n ≤ w.re := (le_div_iff₀ hn0).mp (Int.floor_le _)
  have h2 : w.re < (m + 1) * n := (div_lt_iff₀ hn0).mp (Int.lt_floor_add_one _)
  have h3 : v.re ^ 2 ≤ (n : ℝ) ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
  rw [← hper, ← him]
  refine (tsum_of_norm_bounded (summable_one_div_one_add_sq.hasSum.mul_left _)
    (norm_periodized_term_le hh hA hn v)).trans ?_
  calc Real.exp (π * |v.im| - π * v.im) * (2 * A) * (2 * (1 + v.re ^ 2)) * T
      ≤ Real.exp (π * |v.im| - π * v.im) * (2 * A) * (2 * (1 + (n : ℝ) ^ 2)) * T := by gcongr
    _ = _ := by ring

/-- The periodized function is a polynomial of degree at most `n` in `e^{2πiw/n}`. -/
private theorem exists_polynomial_periodized (hh : MemBernstein h) {A : ℝ}
    (hA : ∀ x : ℝ, (1 + x ^ 2) * ‖h x‖ ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧
      ∀ w : ℂ, q.eval (Function.Periodic.qParam n w) = periodized h n w := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hper := periodic_periodized h n
  have hdiff := differentiable_periodized hh hA hn
  obtain ⟨K, hK⟩ := exists_norm_periodized_le hh hA hn
  set Φ := Function.Periodic.cuspFunction n (periodized h n) with hΦ
  have hbd : BoundedAtFilter (comap im atTop) (periodized h n) := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (0 : ℝ))] with w hw
    have hw' : 0 ≤ w.im := hw
    simpa [abs_of_nonneg hw'] using hK w
  have hΦd : Differentiable ℂ Φ := by
    intro ζ
    rcases eq_or_ne ζ 0 with rfl | hζ
    · exact Function.Periodic.differentiableAt_cuspFunction_zero hn0 hper
        (Eventually.of_forall fun w ↦ hdiff w) hbd
    · rw [← Function.Periodic.qParam_right_inv hn0.ne' hζ]
      exact Function.Periodic.differentiableAt_cuspFunction hn0.ne' hper (hdiff _)
  have hgrowth : ∃ᶠ R in atTop, ∀ ζ ∈ sphere (0 : ℂ) R, ‖Φ ζ‖ ≤ K * R ^ (n : ℝ) := by
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop 1] with R hR ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    set w := Function.Periodic.invQParam n ζ
    have hw : Function.Periodic.qParam n w = ζ := Function.Periodic.qParam_right_inv hn0.ne' hζ0
    have hR' : R = Real.exp (-2 * π * w.im / n) := by
      rw [← Function.Periodic.norm_qParam, hw, hζ]
    have him : w.im ≤ 0 := by
      rw [hR', Real.one_le_exp_iff, le_div_iff₀ hn0] at hR
      nlinarith [Real.pi_pos]
    have hΦw : Φ ζ = periodized h n w := by
      rw [← hw]
      exact Function.Periodic.eq_cuspFunction hn0.ne' hper w
    rw [hΦw]
    refine (hK w).trans_eq ?_
    rw [Real.rpow_natCast, hR', ← Real.exp_natCast_mul, abs_of_nonpos him]
    congr 2
    field_simp
    ring
  obtain ⟨q, hq, hqΦ⟩ := hΦd.exists_eq_polynomial_eval_of_frequently_norm_le_rpow hgrowth
  refine ⟨q, by simpa using hq, fun w ↦ ?_⟩
  rw [← congrFun hqΦ, hΦ]
  exact Function.Periodic.eq_cuspFunction hn0.ne' hper w

/-- Periodization: a function of the Bernstein class that decays like `1 / x²` is the limit of
`e^{-iπw} q_n(e^{2πiw/n})`, with `q_n` a polynomial of degree at most `n`, uniformly on
`[-n/2, n/2]`. -/
theorem MemBernstein.exists_polynomial (hh : MemBernstein h) {A : ℝ}
    (hA : ∀ x : ℝ, (1 + x ^ 2) * ‖h x‖ ≤ A) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ q : ℂ[X], q.natDegree ≤ n ∧ ∀ x : ℝ, |x| ≤ n / 2 →
      ‖q.eval (Circle.exp (2 * π * x / n) : ℂ) - Circle.exp (π * x) * h x‖ ≤ C / n ^ 2 := by
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA 0)
  set S : ℝ := ∑' k : ℤ, 1 / (k : ℝ) ^ 2
  have hSs : Summable (fun k : ℤ ↦ 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  refine ⟨4 * A * S, fun n hn ↦ ?_⟩
  obtain ⟨q, hq, hqe⟩ := exists_polynomial_periodized hh hA hn
  refine ⟨q, hq, fun x hx ↦ ?_⟩
  have h1 : (Circle.exp (2 * π * x / n) : ℂ) = Function.Periodic.qParam n x := by
    rw [Circle.coe_exp, Function.Periodic.qParam]
    push_cast
    ring_nf
  rw [h1, hqe, periodized, (summable_periodized hh hA hn x).tsum_eq_add_tsum_ite 0]
  have h0 : Complex.exp (π * (x + n * ((0 : ℤ) : ℂ)) * I) * h (x + n * ((0 : ℤ) : ℂ))
      = Circle.exp (π * x) * h x := by
    simp [Circle.coe_exp]
  rw [h0, add_sub_cancel_left, show 4 * A * S / (n : ℝ) ^ 2 = 4 * A / n ^ 2 * S by ring]
  refine tsum_of_norm_bounded (hSs.hasSum.mul_left _) fun k ↦ ?_
  split_ifs with hk
  · rw [norm_zero]
    positivity
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  set y : ℝ := x + n * k with hy
  have hyc : (x : ℂ) + n * k = (y : ℂ) := by simp [hy]
  have hye : ‖Complex.exp (π * (y : ℂ) * I)‖ = 1 := by
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  rw [hyc, norm_mul, hye, one_mul]
  have hylow : n * |(k : ℝ)| / 2 ≤ |y| := by
    have h2 : |(n : ℝ) * k| ≤ |y| + |x| := by
      have := abs_sub y x
      rwa [show y - x = n * k by rw [hy]; ring] at this
    rw [abs_mul, Nat.abs_cast] at h2
    nlinarith
  have hy2 : (n : ℝ) ^ 2 * (k : ℝ) ^ 2 / 4 ≤ y ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hylow 2
    rw [sq_abs, div_pow, mul_pow, sq_abs] at this
    linarith
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 * (k : ℝ) ^ 2 / 4 := by positivity
  rw [show 4 * A / (n : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) = A / ((n : ℝ) ^ 2 * (k : ℝ) ^ 2 / 4) by
    field_simp, le_div_iff₀ hpos, mul_comm]
  refine le_trans ?_ (hA y)
  gcongr
  linarith

/-- On a weak limit, a bound for a continuous function that vanishes at infinity passes to the
approximating sets, up to an arbitrarily small error. -/
private theorem eventually_norm_le_of_weaklyConverges {S : ℕ → Set ℝ}
    (hW : WeaklyConverges S Λ) (hh : Continuous h) {A : ℝ}
    (hA : ∀ x : ℝ, (1 + x ^ 2) * ‖h x‖ ≤ A) {s : ℝ} (hs0 : 0 ≤ s) (hs : ∀ t ∈ Λ, ‖h t‖ ≤ s)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop, ∀ t ∈ S k, ‖h t‖ ≤ s + η := by
  set A₁ : ℝ := max 1 (A / η)
  have hcont : ContinuousOn (fun t : ℝ ↦ h t) (Icc (-(A₁ + 1)) (A₁ + 1)) :=
    (hh.comp continuous_ofReal).continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) η hη
  filter_upwards [weaklyConverges_iff.mp hW A₁ (min δ 1) (lt_min hδ one_pos)] with k hk t ht
  rcases le_or_gt |t| A₁ with htA | htA
  · obtain ⟨y, hy, hty⟩ := hk.1 t ht htA
    have hy1 : |t - y| < 1 := hty.trans_le (min_le_right _ _)
    have htI : t ∈ Icc (-(A₁ + 1)) (A₁ + 1) := by
      have := abs_le.mp htA
      constructor <;> linarith
    have hyI : y ∈ Icc (-(A₁ + 1)) (A₁ + 1) := by
      have := abs_le.mp htA
      have := abs_lt.mp hy1
      constructor <;> linarith
    have hd := hu t htI y hyI (by
      rw [Real.dist_eq]
      exact hty.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hd
    linarith [hs y hy, norm_le_norm_add_norm_sub' (h t) (h y)]
  · have h1 : 1 ≤ A₁ := le_max_left _ _
    have h2 : A ≤ A₁ * η := (div_le_iff₀ hη).mp (le_max_right _ _)
    have h3 : A₁ ≤ t ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have h4 : (1 + t ^ 2) * ‖h t‖ ≤ (1 + t ^ 2) * η :=
      (hA t).trans (h2.trans (mul_le_mul_of_nonneg_right (by linarith) hη.le))
    linarith [le_of_mul_le_mul_left h4 (by positivity)]

/-- The sampling inequality on a weak limit for the functions that decay like `1 / x²`. -/
private theorem norm_le_of_isWeakLimit_of_sq {C : ℝ} (hC : 0 < C) (hZ : IsMZWith ∞ C Z)
    (hΛ : Z.IsWeakLimit Λ) (hh : MemBernstein h) {A : ℝ} (hA : ∀ x : ℝ, (1 + x ^ 2) * ‖h x‖ ≤ A)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : ∀ t ∈ Λ, ‖h t‖ ≤ s) (x : ℝ) : ‖h x‖ ≤ C * s := by
  obtain ⟨φ, τ, hφ, hW⟩ := hΛ
  obtain ⟨C', hC'⟩ := hh.exists_polynomial hA
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set η := ε / C with hη
  have hηpos : 0 < η := div_pos hε hC
  rw [show C * s + ε = C * (s + η) by rw [hη]; field_simp]
  have hn : Tendsto (fun k ↦ (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have he : Tendsto (fun k ↦ C' / (φ k : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hn)
  have hlim : Tendsto (fun k ↦ C * (s + η + C' / (φ k : ℝ) ^ 2) + C' / (φ k : ℝ) ^ 2) atTop
      (𝓝 (C * (s + η))) := by
    simpa using ((he.const_add (s + η)).const_mul C).add he
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_norm_le_of_weaklyConverges hW hh.differentiable.continuous hA hs0 hs
    hηpos, hn.eventually_ge_atTop (max 1 (2 * |x|))] with k hk hkn
  set n := φ k
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hkn
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hxn : |x| ≤ n / 2 := by linarith [(le_max_right (1 : ℝ) (2 * |x|)).trans hkn]
  obtain ⟨q, hq, hqa⟩ := hC' n hn1'
  set c : Circle := Circle.exp (-(2 * π * τ k / n)) with hc
  set qt : ℂ[X] := q.comp (Polynomial.C (c : ℂ) * X) with hqt
  have hqtd : qt.natDegree ≤ n := (natDegree_comp_C_mul_X_le _ _).trans hq
  have hqte : ∀ z : Circle, qt.eval (z : ℂ) = q.eval ((c * z : Circle) : ℂ) := by
    intro z
    simp [hqt]
  have hsample := hZ n qt hqtd
  rw [ite_eq_left rfl] at hsample
  have hsup : ⨆ j, ‖qt.eval (Z.pt n j : ℂ)‖ ≤ s + η + C' / (n : ℝ) ^ 2 := by
    refine ciSup_le fun j ↦ ?_
    obtain ⟨θ, hθ, hzθ⟩ := exists_eq_mul_circleExp (c * Z.pt n j) 1
    rw [one_mul] at hzθ
    set t : ℝ := θ * n / (2 * π) with ht
    have htθ : 2 * π * t / n = θ := by
      rw [ht]
      field_simp
    have htn : |t| ≤ n / 2 := by
      rw [ht, abs_div, abs_mul, Nat.abs_cast, abs_of_pos Real.two_pi_pos,
        div_le_iff₀ Real.two_pi_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have htS : t ∈ (fun u ↦ u - τ k) '' Z.lift n := by
      refine ⟨t + τ k, ⟨j, ?_⟩, by ring⟩
      rw [show 2 * π * (t + τ k) / n = 2 * π * t / n + 2 * π * τ k / n by ring, htθ,
        Circle.exp_add, ← hzθ, hc, Circle.exp_neg, mul_comm, mul_inv_cancel_left]
    have h1 := hqa t htn
    rw [htθ, ← hzθ, ← hqte] at h1
    have h2 := norm_le_norm_add_norm_sub' (qt.eval (Z.pt n j : ℂ)) (Circle.exp (π * t) * h t)
    rw [norm_mul, Circle.norm_coe, one_mul] at h2
    linarith [hk t htS]
  have h1 := hsample (Circle.exp (2 * π * (x + τ k) / n))
  have h2 : c * Circle.exp (2 * π * (x + τ k) / n) = Circle.exp (2 * π * x / n) := by
    rw [hc, ← Circle.exp_add]
    congr 1
    ring
  rw [hqte, h2] at h1
  have h3 := hqa x hxn
  have h4 := norm_le_norm_add_norm_sub
    (q.eval (Circle.exp (2 * π * x / n) : ℂ)) (Circle.exp (π * x) * h x)
  rw [norm_mul, Circle.norm_coe, one_mul] at h4
  linarith [mul_le_mul_of_nonneg_left hsup hC.le]

/-- The entire function `sin w / w`. -/
private def csinc : ℂ → ℂ := dslope Complex.sin 0

/-- The difference quotient of an entire function is entire. -/
private theorem differentiable_dslope {g : ℂ → ℂ} (hg : Differentiable ℂ g) (c : ℂ) :
    Differentiable ℂ (dslope g c) :=
  differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hg.differentiableOn)

/-- The function `sin w / w` is entire. -/
private theorem differentiable_csinc : Differentiable ℂ csinc :=
  differentiable_dslope Complex.differentiable_sin 0

/-- `csinc w = sin w / w` for `w ≠ 0`. -/
private theorem csinc_of_ne {w : ℂ} (hw : w ≠ 0) : csinc w = Complex.sin w / w := by
  simp [csinc, dslope_of_ne _ hw, slope_def_field]

/-- `csinc 0 = 1`. -/
private theorem csinc_zero : csinc 0 = 1 := by
  simp [csinc]

/-- `|sin w / w| ≤ e^{|Im w|}`. -/
private theorem norm_csinc_le (w : ℂ) : ‖csinc w‖ ≤ Real.exp |w.im| := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [csinc_zero]
  have hint : ∫ u in (0 : ℝ)..1, Complex.cos (w * u) = csinc w := by
    have hd : ∀ u : ℝ,
      HasDerivAt (fun u : ℝ ↦ Complex.sin (w * u) / w) (Complex.cos (w * u)) u := by
      intro u
      have := (((hasDerivAt_id (u : ℂ)).const_mul w).csin.div_const w).comp_ofReal
      simpa [hw] using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      (Continuous.intervalIntegrable (by fun_prop) _ _), csinc_of_ne hw]
    simp
  rw [← hint]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp |w.im|)
    fun u hu ↦ (Complex.norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at hu
  rw [im_mul_ofReal, abs_mul, abs_of_pos hu.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hu.2

/-- The Fejér-type kernel `(sin (πw/2) / (πw/2))²`. -/
private def fejer (w : ℂ) : ℂ := csinc (π / 2 * w) ^ 2

/-- The kernel is entire. -/
private theorem differentiable_fejer : Differentiable ℂ fejer :=
  (differentiable_csinc.comp (differentiable_id.const_mul _)).pow 2

/-- The kernel is `1` at `0`. -/
private theorem fejer_zero : fejer 0 = 1 := by
  simp [fejer, csinc_zero]

/-- The kernel has exponential type `π`. -/
private theorem norm_fejer_le (w : ℂ) : ‖fejer w‖ ≤ Real.exp (π * |w.im|) := by
  have him : ((π : ℂ) / 2 * w).im = π / 2 * w.im := by
    rw [← ofReal_ofNat, ← ofReal_div, im_ofReal_mul]
  rw [fejer, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_csinc_le _) 2).trans_eq ?_
  rw [← Real.exp_natCast_mul, him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
  congr 1
  push_cast
  ring

/-- On the real line the kernel decays like `1 / x²`. -/
private theorem one_add_sq_mul_norm_fejer_le (x : ℝ) : (1 + x ^ 2) * ‖fejer x‖ ≤ 2 := by
  have h1 : ‖fejer x‖ ≤ 1 := (norm_fejer_le x).trans_eq (by simp)
  have h2 : x ^ 2 * ‖fejer x‖ ≤ 1 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hy : (π : ℂ) / 2 * x = ((π / 2 * x : ℝ) : ℂ) := by push_cast; ring
    have hy0 : π / 2 * x ≠ 0 := mul_ne_zero (by positivity) hx
    rw [fejer, hy, csinc_of_ne (ofReal_ne_zero.mpr hy0), ← ofReal_sin, ← ofReal_div, norm_pow,
      norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_div_assoc',
      div_le_one (sq_pos_of_ne_zero hy0)]
    have h3 : 1 ≤ (π / 2) ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
    calc x ^ 2 * Real.sin (π / 2 * x) ^ 2 ≤ x ^ 2 * 1 := by
          gcongr
          exact Real.sin_sq_le_one _
      _ ≤ (π / 2 * x) ^ 2 := by
          rw [mul_one, mul_pow]
          exact le_mul_of_one_le_left (sq_nonneg _) h3
  linarith

/-- On the real line the kernel decays like `1 / |x|`. -/
private theorem one_add_abs_mul_norm_fejer_le (x : ℝ) : (1 + |x|) * ‖fejer x‖ ≤ 4 := by
  have : 1 + |x| ≤ 2 * (1 + x ^ 2) := by
    nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_right this (norm_nonneg (fejer x)),
    one_add_sq_mul_norm_fejer_le x]

/-- The regularizations `h((1 - η) t) fejer(η t)` of a function that decays like `1 / |t|` converge
to it uniformly on the real line. -/
private theorem eventually_norm_regularized_sub_le (hh : Continuous h) {A : ℝ}
    (hA : ∀ x : ℝ, (1 + |x|) * ‖h x‖ ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, ‖h ((1 - η) * t) * fejer (η * t) - h t‖ ≤ ε := by
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA 0)
  have hdec : ∀ t : ℝ, ‖h t‖ ≤ A / (1 + |t|) := fun t ↦ by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hA t
  set F : ℝ → ℝ → ℂ := fun η t ↦ h ((1 - η) * t) * fejer (η * t) with hF
  have hF0 : ∀ t : ℝ, F 0 t = h t := fun t ↦ by simp [hF, fejer_zero]
  have hFc : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2 - F 0 p.2) := by
    have := differentiable_fejer.continuous
    simp only [hF]
    fun_prop
  change ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t : ℝ, ‖F η t - h t‖ ≤ ε
  set R : ℝ := 4 * A / ε with hR
  have hRe : ε * R = 4 * A := by rw [hR]; field_simp
  have hcpt : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-R) R, ‖F η t - F 0 t‖ < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ ↦ ?_
    exact hFc.norm.continuousAt.eventually_lt_const (by simpa using hε)
  filter_upwards [nhdsWithin_le_nhds hcpt, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with η hη hη2 t
  by_cases ht : t ∈ Icc (-R) R
  · rw [← hF0]
    exact (hη t ht).le
  have htR : R < |t| := by
    rw [mem_Icc, ← abs_le, not_le] at ht
    exact ht
  have hsmall : A / (1 + |t| / 2) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left htR.le hε.le]
  have h1 : ‖h t‖ ≤ ε / 2 := by
    refine (hdec t).trans (le_trans ?_ hsmall)
    gcongr
    linarith [abs_nonneg t]
  have h2 : ‖F η t‖ ≤ ε / 2 := by
    have hf1 : ‖fejer (η * t)‖ ≤ 1 := by
      rw [← ofReal_mul]
      exact (norm_fejer_le _).trans_eq (by simp)
    rw [hF]
    dsimp only
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hf1).trans ?_
    have hcast : (1 - (η : ℂ)) * t = (((1 - η) * t : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    refine (hdec _).trans (le_trans ?_ hsmall)
    gcongr
    rw [abs_mul, abs_of_pos (by linarith [hη2.2] : 0 < 1 - η)]
    nlinarith [abs_nonneg t, hη2.2]
  linarith [norm_sub_le (F η t) (h t)]

/-- The sampling inequality on a weak limit, for the functions of the Bernstein class that decay
like `1 / |x|`. -/
theorem IsMZWith.norm_le_of_isWeakLimit {C : ℝ} (hC : 0 < C) (hZ : IsMZWith ∞ C Z)
    (hΛ : Z.IsWeakLimit Λ) (hh : MemBernstein h) {A : ℝ} (hA : ∀ x : ℝ, (1 + |x|) * ‖h x‖ ≤ A)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : ∀ t ∈ Λ, ‖h t‖ ≤ s) (x : ℝ) : ‖h x‖ ≤ C * s := by
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA 0)
  have hdec : ∀ t : ℝ, ‖h t‖ ≤ A / (1 + |t|) := fun t ↦ by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hA t
  have hbd : ∀ t : ℝ, ‖h t‖ ≤ A := fun t ↦
    (hdec t).trans (div_le_self hA0 (by linarith [abs_nonneg t]))
  set F : ℝ → ℝ → ℂ := fun η t ↦ h ((1 - η) * t) * fejer (η * t)
  -- the regularized functions converge uniformly on the real line
  have huni : ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t : ℝ, ‖F η t - h t‖ ≤ ε :=
    fun ε hε ↦ eventually_norm_regularized_sub_le hh.differentiable.continuous hA hε
  -- the sampling inequality for the regularized functions
  have hreg : ∀ η ∈ Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → (∀ t : ℝ, ‖F η t - h t‖ ≤ ε) →
      ‖F η x‖ ≤ C * (s + ε) := by
    intro η hη ε hε hu
    have hη0 := hη.1
    have h1η : 0 < 1 - η := by linarith [hη.2]
    set g : ℂ → ℂ := fun w ↦ h ((1 - η) * w) * fejer (η * w) with hg
    have hgF : ∀ t : ℝ, g t = F η t := fun t ↦ rfl
    have hgB : MemBernstein g := by
      refine memBernstein_of_norm_le (M := A) ?_ fun w ↦ ?_
      · exact (hh.differentiable.comp (differentiable_id.const_mul _)).mul
          (differentiable_fejer.comp (differentiable_id.const_mul _))
      have him1 : ((1 - (η : ℂ)) * w).im = (1 - η) * w.im := by
        rw [← ofReal_one, ← ofReal_sub, im_ofReal_mul]
      have h1 := hh.norm_le hbd ((1 - η) * w)
      have h2 := norm_fejer_le (η * w)
      rw [him1, abs_mul, abs_of_pos h1η] at h1
      rw [im_ofReal_mul, abs_mul, abs_of_pos hη0] at h2
      rw [hg]
      dsimp only
      rw [norm_mul]
      refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have hgd : ∀ t : ℝ, (1 + t ^ 2) * ‖g t‖ ≤ 2 * A / η ^ 2 := by
      intro t
      have h1 : ‖h ((1 - η) * t)‖ ≤ A := by
        rw [← ofReal_one, ← ofReal_sub, ← ofReal_mul]
        exact hbd _
      have h2 := one_add_sq_mul_norm_fejer_le (η * t)
      rw [ofReal_mul] at h2
      have h3 : η ^ 2 * (1 + t ^ 2) ≤ 1 + (η * t) ^ 2 := by
        have : η ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη.2.le
        nlinarith
      have h4 : η ^ 2 * (1 + t ^ 2) * ‖fejer (η * t)‖ ≤ 2 :=
        (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h2
      rw [le_div_iff₀ (pow_pos hη0 2), hg]
      dsimp only
      rw [norm_mul]
      calc (1 + t ^ 2) * (‖h ((1 - η) * t)‖ * ‖fejer (η * t)‖) * η ^ 2
          = ‖h ((1 - η) * t)‖ * (η ^ 2 * (1 + t ^ 2) * ‖fejer (η * t)‖) := by ring
        _ ≤ A * 2 := mul_le_mul h1 h4 (by positivity) hA0
        _ = 2 * A := mul_comm _ _
    refine norm_le_of_isWeakLimit_of_sq hC hZ hΛ hgB hgd (add_nonneg hs0 hε) (fun t ht ↦ ?_) x
    rw [hgF]
    linarith [norm_le_norm_add_norm_sub' (F η t) (h t), hs t ht, hu t]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (C + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by linarith)
  have hδε : (C + 1) * δ = ε := by rw [hδ]; field_simp
  obtain ⟨η, hu, hη⟩ :=
    ((huni δ hδ0).and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  have h1 := hreg η hη δ hδ0.le hu
  have h2 := norm_le_norm_add_norm_sub (F η x) (h x)
  linarith [hu x]

/-- A weak limit of a Marcinkiewicz-Zygmund family for `L^∞` is relatively dense. -/
private theorem exists_mem_abs_sub_le {C : ℝ} (hC : 0 < C) (hZ : IsMZWith ∞ C Z)
    (hΛ : Z.IsWeakLimit Λ) (x₀ : ℝ) : ∃ l ∈ Λ, |l - x₀| ≤ 2 * C + 1 := by
  by_contra! hfar
  set g : ℂ → ℂ := fun w ↦ fejer (w - x₀)
  have hgt : ∀ t : ℝ, g t = fejer ((t - x₀ : ℝ) : ℂ) := fun t ↦ by rw [ofReal_sub]
  have hgB : MemBernstein g := by
    refine memBernstein_of_norm_le (M := 1)
      (differentiable_fejer.comp (differentiable_id.sub_const _)) fun w ↦ ?_
    rw [one_mul]
    exact (norm_fejer_le _).trans_eq (by simp)
  have hgd : ∀ t : ℝ, (1 + |t|) * ‖g t‖ ≤ (1 + |x₀|) * 4 := by
    intro t
    have h1 : 1 + |t| ≤ (1 + |x₀|) * (1 + |t - x₀|) := by
      have := abs_sub_abs_le_abs_sub t x₀
      nlinarith [mul_nonneg (abs_nonneg x₀) (abs_nonneg (t - x₀))]
    rw [hgt]
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (one_add_abs_mul_norm_fejer_le _) (by positivity)
  set s : ℝ := 2 / (1 + (2 * C + 1) ^ 2) with hs
  have hgΛ : ∀ t ∈ Λ, ‖g t‖ ≤ s := by
    intro t ht
    have h1 : (2 * C + 1) ^ 2 ≤ (t - x₀) ^ 2 := by
      rw [← sq_abs (t - x₀)]
      exact pow_le_pow_left₀ (by positivity) (hfar t ht).le 2
    rw [hs, le_div_iff₀ (by positivity), hgt, mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
      (one_add_sq_mul_norm_fejer_le _)
  have h1 := IsMZWith.norm_le_of_isWeakLimit hC hZ hΛ hgB hgd (by positivity) hgΛ x₀
  rw [hgt, sub_self, ofReal_zero, fejer_zero, norm_one, hs, mul_div_assoc',
    one_le_div (by positivity)] at h1
  nlinarith

/-- The sum of `1 / |x - λ|` over a weak limit diverges. -/
private theorem exists_finset_lt_sum_one_div {C : ℝ} (hC : 0 < C) (hZ : IsMZWith ∞ C Z)
    (hΛ : Z.IsWeakLimit Λ) {x : ℝ} (hx : x ∉ Λ) (B : ℝ) :
    ∃ F : Finset ℝ, ↑F ⊆ Λ ∧ B < ∑ l ∈ F, 1 / |x - l| := by
  set ρ : ℝ := 2 * C + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  choose l hl hlρ using fun i : ℕ ↦ exists_mem_abs_sub_le hC hZ hΛ ((4 * i + 1) * (ρ + 1))
  rw [← hρ] at hlρ
  have hmono : StrictMono l := by
    refine strictMono_nat_of_lt_succ fun i ↦ ?_
    have h1 := (abs_le.mp (hlρ i)).2
    have h2 := (abs_le.mp (hlρ (i + 1))).1
    push_cast at h2
    linarith
  set D : ℝ := |x| + 6 * (ρ + 1) with hD
  have hD0 : 0 < D := by positivity
  have hterm : ∀ i : ℕ, D⁻¹ * (1 / ((i : ℝ) + 1)) ≤ 1 / |x - l i| := by
    intro i
    have hpos : 0 < |x - l i| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hx (h ▸ hl i))
    rw [inv_eq_one_div, one_div_mul_one_div]
    refine one_div_le_one_div_of_le hpos ?_
    have h1 := abs_le.mp (hlρ i)
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h2 : |l i| ≤ (4 * i + 1) * (ρ + 1) + ρ := by
      have : (0 : ℝ) ≤ (4 * i + 1) * (ρ + 1) := by positivity
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
    refine (abs_sub _ _).trans ?_
    rw [hD]
    nlinarith [mul_nonneg (abs_nonneg x) hi, mul_nonneg hρ0.le hi]
  obtain ⟨N, hN⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (D * B)).exists
  refine ⟨(Finset.range N).image l, ?_, ?_⟩
  · rw [Finset.coe_image]
    exact image_subset_iff.mpr fun i _ ↦ hl i
  rw [Finset.sum_image hmono.injective.injOn]
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun i _ ↦ hterm i)
  rw [← Finset.mul_sum, lt_inv_mul_iff₀ hD0]
  exact hN

/-! ### The difference quotients of a function of the Bernstein class -/

/-- Cauchy's estimate on the discs of radius `1` centred at real points. -/
private theorem norm_le_on_unit_sphere (hf : MemBernstein f) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M)
    (l : ℝ) {z : ℂ} (hz : z ∈ sphere (l : ℂ) 1) : ‖f z‖ ≤ M * Real.exp π := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine (hf.norm_le hM z).trans ?_
  gcongr
  have h1 : |z.im| ≤ 1 := by
    have := abs_im_le_norm (z - l)
    rw [mem_sphere_iff_norm] at hz
    simpa [hz] using this
  exact mul_le_of_le_one_right Real.pi_pos.le h1

/-- Bernstein-type bound for the derivative on the real line. -/
private theorem norm_deriv_le (hf : MemBernstein f) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (l : ℝ) :
    ‖deriv f l‖ ≤ M * Real.exp π := by
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hf.differentiable.diffContOnCl
    fun z hz ↦ norm_le_on_unit_sphere hf hM l hz
  rwa [div_one] at this

/-- The difference quotient at a zero `l` of `f` is `f(w) / (w - l)`. -/
private theorem dslope_eq_div {l : ℝ} (hl : f l = 0) {w : ℂ} (hw : w ≠ l) :
    dslope f l w = f w / (w - l) := by
  rw [dslope_of_ne _ hw, slope_def_field, hl, sub_zero]

/-- The difference quotients at zeros have uniform exponential type. -/
private theorem norm_dslope_le (hf : MemBernstein f) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {l : ℝ}
    (hl : f l = 0) (w : ℂ) : ‖dslope f l w‖ ≤ M * Real.exp π * Real.exp (π * |w.im|) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have he : 1 ≤ Real.exp π := Real.one_le_exp Real.pi_pos.le
  have hew : 1 ≤ Real.exp (π * |w.im|) := Real.one_le_exp (by positivity)
  rcases le_or_gt 1 ‖w - l‖ with h1 | h1
  · have hne : w ≠ l := by
      rintro rfl
      rw [sub_self, norm_zero] at h1
      linarith
    rw [dslope_eq_div hl hne, norm_div]
    refine (div_le_self (norm_nonneg _) h1).trans ((hf.norm_le hM w).trans ?_)
    gcongr
    exact le_mul_of_one_le_right hM0 he
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hew)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (l : ℂ) 1) isBounded_ball
      (differentiable_dslope hf.differentiable l).diffContOnCl (fun z hz ↦ ?_)
      (subset_closure (mem_ball_iff_norm.mpr h1))
    rw [frontier_ball _ one_ne_zero] at hz
    have hz1 : ‖z - l‖ = 1 := mem_sphere_iff_norm.mp hz
    have hne : z ≠ l := by
      rintro rfl
      simp at hz1
    rw [dslope_eq_div hl hne, norm_div, hz1, div_one]
    exact norm_le_on_unit_sphere hf hM l hz

/-- On the real line the difference quotients at zeros decay like `1 / |t|`. -/
private theorem one_add_abs_mul_norm_dslope_le (hf : MemBernstein f) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {l : ℝ} (hl : f l = 0) (t : ℝ) :
    (1 + |t|) * ‖dslope f l t‖ ≤ M * Real.exp π * (2 + |l|) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have he : 1 ≤ Real.exp π := Real.one_le_exp Real.pi_pos.le
  have htl : 1 + |t| ≤ 1 + |l| + |t - l| := by linarith [abs_sub_abs_le_abs_sub t l]
  rcases le_or_gt 1 |t - l| with h1 | h1
  · have hne : (t : ℂ) ≠ l := by
      rintro h
      rw [ofReal_inj.mp h, sub_self, abs_zero] at h1
      linarith
    have hpos : 0 < |t - l| := by linarith
    have h2 : 1 + |t| ≤ (2 + |l|) * |t - l| := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + |l|)]
    rw [dslope_eq_div hl hne, norm_div, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      mul_div_assoc', div_le_iff₀ hpos]
    calc (1 + |t|) * ‖f t‖ ≤ (2 + |l|) * |t - l| * M := by
          gcongr
          exact hM t
      _ = M * 1 * (2 + |l|) * |t - l| := by ring
      _ ≤ M * Real.exp π * (2 + |l|) * |t - l| := by gcongr
  · have h2 : ‖dslope f l t‖ ≤ M * Real.exp π := by
      simpa using norm_dslope_le hf hM hl t
    rw [mul_comm (M * Real.exp π)]
    exact mul_le_mul (by linarith) h2 (norm_nonneg _) (by positivity)

/-- The first half of Theorem 19: the weak limits of a Marcinkiewicz-Zygmund family for `L^∞` are
uniqueness sets for the Bernstein class. -/
theorem IsMZ.isUniquenessSet_of_isWeakLimit (hZ : IsMZ ∞ Z) (hΛ : Z.IsWeakLimit Λ) :
    IsUniquenessSet {f | MemBernstein f} Λ := by
  obtain ⟨C, hC, hMZ⟩ := hZ
  intro f hf hf0
  replace hf : MemBernstein f := hf
  obtain ⟨M, hM⟩ := hf.bounded
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfz : ∀ x : ℝ, f x = 0 := by
    intro x
    by_cases hx : x ∈ Λ
    · exact hf0 x hx
    set K : ℝ := C * (M * Real.exp π)
    -- the finite sums of `1 / |x - λ|` over `Λ` are bounded
    have hsum : ∀ F : Finset ℝ, ↑F ⊆ Λ → ‖f x‖ * ∑ l ∈ F, 1 / |x - l| ≤ K := by
      intro F hF
      set g : ℂ → ℂ := fun w ↦ ∑ l ∈ F, (Real.sign (x - l) : ℂ) * dslope f l w with hg
      have hsign : ∀ l : ℝ, ‖(Real.sign (x - l) : ℂ)‖ ≤ 1 := fun l ↦ by
        rcases Real.sign_apply_eq (x - l) with h | h | h <;> simp [h]
      have hgB : MemBernstein g := by
        refine memBernstein_of_norm_le (M := ∑ _l ∈ F, M * Real.exp π) ?_ fun w ↦ ?_
        · exact Differentiable.fun_sum fun l _ ↦
            (differentiable_dslope hf.differentiable l).const_mul _
        rw [Finset.sum_mul]
        refine norm_sum_le_of_le _ fun l _ ↦ ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hsign l)).trans
          (norm_dslope_le hf hM (hf0 l (hF ‹_›)) w)
      have hgd : ∀ t : ℝ, (1 + |t|) * ‖g t‖ ≤ ∑ l ∈ F, M * Real.exp π * (2 + |l|) := by
        intro t
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg _) (hsign l)) (by positivity)).trans ?_
        exact one_add_abs_mul_norm_dslope_le hf hM (hf0 l (hF ‹_›)) t
      have hgΛ : ∀ μ ∈ Λ, ‖g μ‖ ≤ M * Real.exp π := by
        intro μ hμ
        have hzero : ∀ l ∈ F, l ≠ μ → (Real.sign (x - l) : ℂ) * dslope f l μ = 0 := by
          intro l hl hlμ
          rw [dslope_of_ne _ (by exact_mod_cast hlμ.symm), slope_def_field, hf0 μ hμ,
            hf0 l (hF hl)]
          simp
        by_cases hμF : μ ∈ F
        · rw [hg]
          dsimp only
          rw [Finset.sum_eq_single_of_mem μ hμF hzero, norm_mul, dslope_same]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hsign μ)).trans (norm_deriv_le hf hM μ)
        · rw [hg]
          dsimp only
          rw [Finset.sum_eq_zero fun l hl ↦ hzero l hl (ne_of_mem_of_not_mem hl hμF), norm_zero]
          positivity
      have hgx : g x = f x * ((∑ l ∈ F, 1 / |x - l| : ℝ) : ℂ) := by
        rw [hg]
        dsimp only
        rw [ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hxl : x - l ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hF hl)
        have hsg : Real.sign (x - l) / (x - l) = 1 / |x - l| := by
          rcases lt_or_gt_of_ne hxl with h | h
          · rw [Real.sign_of_neg h, abs_of_neg h, neg_div, div_neg]
          · rw [Real.sign_of_pos h, abs_of_pos h]
        rw [dslope_of_ne _ (by exact_mod_cast sub_ne_zero.mp hxl), slope_def_field,
          hf0 l (hF hl), sub_zero, ← hsg, ofReal_div, ofReal_sub]
        ring
      have h1 := IsMZWith.norm_le_of_isWeakLimit hC hMZ hΛ hgB hgd (by positivity) hgΛ x
      rwa [hgx, norm_mul, norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun l _ ↦ by positivity)] at h1
    by_contra hfx
    have hfx0 : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
    obtain ⟨F, hF, hlt⟩ := exists_finset_lt_sum_one_div hC hMZ hΛ hx (K / ‖f x‖)
    rw [div_lt_iff₀' hfx0] at hlt
    exact (hsum F hF).not_gt hlt
  have han : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.differentiable.analyticAt z
  refine han.eq_of_frequently_eq (g := 0) (z₀ := 0) analyticOnNhd_const ?_
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  exact ht.frequently (Frequently.of_forall hfz)

end MZ
