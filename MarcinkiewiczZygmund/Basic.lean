/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Defs

/-!
# Integrals over the circle, arcs, and an auxiliary polynomial (M01)

Rotations, growth of polynomials off the circle, comparison of arcs and chords, the roots of unity,
the number of points of a family in an arc, uniqueness in one generation, and the polynomial `a`, of
degree at most `K`, with `a(1) = 1` and `∫ |a|^p ≤ 4π / (K + 1)`, that localizes the inequalities.

## Implementation notes

* `circlePow p f` is the `p`-th power of the norm (not divided by `2π`). Parseval's identity
  `circlePow_two_eval` is Mathlib's `Polynomial.sum_sq_norm_coeff_eq_circleAverage`.
* The bounds off the circle (`norm_eval_le_of_forall_circle`,
  `norm_eval_le_mul_pow_of_forall_circle`) are the maximum principle, applied outside the disc to
  `Polynomial.reflect`.
* `unityRoot K l` is the `l`-th point of the generation `n` of `rootsFamily M` when `M n = K`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ} {Z : TriangularFamily}

/-! ## Integrals over the circle -/

/-- The integrals over the circle are nonnegative. -/
theorem circlePow_nonneg (p : ℝ) (f : ℂ → ℂ) : 0 ≤ circlePow p f := by
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity

/-- `circleMap 0 r θ` in terms of `Circle.exp`. -/
theorem circleMap_zero_eq_mul_circleExp (r θ : ℝ) : circleMap 0 r θ = r * (Circle.exp θ : ℂ) := by
  rw [circleMap_zero, Circle.coe_exp]

/-- The integral over the circle of a constant. -/
theorem circlePow_const (p : ℝ) (c : ℂ) : circlePow p (fun _ ↦ c) = 2 * π * ‖c‖ ^ p := by
  simp [circlePow]

/-- The integral over the circle of a polynomial of degree `0`. -/
theorem circlePow_eval_of_natDegree_eq_zero (p : ℝ) {q : ℂ[X]} (hq : q.natDegree = 0) :
    circlePow p (q.eval ·) = 2 * π * ‖q.coeff 0‖ ^ p := by
  rw [eq_C_of_natDegree_eq_zero hq]
  simp [circlePow]

/-- **Parseval's identity** for polynomials. -/
theorem circlePow_two_eval {q : ℂ[X]} {N : ℕ} (hq : q.natDegree < N) :
    circlePow 2 (q.eval ·) = 2 * π * ∑ k ∈ Finset.range N, ‖q.coeff k‖ ^ 2 := by
  have hsum : ∑ k ∈ Finset.range N, ‖q.coeff k‖ ^ 2 = ∑ k ∈ q.support, ‖q.coeff k‖ ^ 2 := by
    refine (Finset.sum_subset (supp_subset_range hq) fun k _ hk ↦ ?_).symm
    rw [notMem_support_iff.1 hk, norm_zero, zero_pow two_ne_zero]
  rw [hsum, sum_sq_norm_coeff_eq_circleAverage, Real.circleAverage_def, smul_eq_mul,
    mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  simp only [circlePow, circleMap_zero_eq_mul_circleExp, Complex.ofReal_one, one_mul,
    Real.rpow_two]

/-- The integrals over the circle are invariant under rotations. -/
theorem circlePow_mul_left (p : ℝ) (f : ℂ → ℂ) (w : Circle) :
    circlePow p (fun z ↦ f (w * z)) = circlePow p f := by
  have hper : Function.Periodic (fun θ : ℝ ↦ ‖f (Circle.exp θ)‖ ^ p) (2 * π) := fun θ ↦ by
    simp only [Circle.periodic_exp θ]
  have h (θ : ℝ) : (w : ℂ) * Circle.exp θ = Circle.exp (Complex.arg w + θ) := by
    rw [Circle.exp_add, Circle.exp_arg, Circle.coe_mul]
  simp only [circlePow, h]
  rw [intervalIntegral.integral_comp_add_left (fun θ : ℝ ↦ ‖f (Circle.exp θ)‖ ^ p),
    add_zero, hper.intervalIntegral_add_eq _ 0, zero_add]

/-- The integrals over the circle are invariant under `z ↦ u / z`. -/
theorem circlePow_mul_inv (p : ℝ) (f : ℂ → ℂ) (u : Circle) :
    circlePow p (fun z ↦ f (u * z⁻¹)) = circlePow p f := by
  have hper : Function.Periodic (fun θ : ℝ ↦ ‖f (Circle.exp θ)‖ ^ p) (2 * π) := fun θ ↦ by
    simp only [Circle.periodic_exp θ]
  have h (θ : ℝ) : (u : ℂ) * (Circle.exp θ : ℂ)⁻¹ = Circle.exp (Complex.arg u - θ) := by
    rw [Circle.exp_sub, Circle.exp_arg, Circle.coe_div, div_eq_mul_inv]
  simp only [circlePow, h]
  rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ ↦ ‖f (Circle.exp θ)‖ ^ p),
    sub_zero, show Complex.arg u = Complex.arg u - 2 * π + 2 * π by ring,
    add_sub_cancel_right, hper.intervalIntegral_add_eq _ 0, zero_add]

/-- `θ ↦ |q(e^{iθ})|^p` is integrable. -/
theorem intervalIntegrable_norm_eval_rpow (hp : 0 ≤ p) (q : ℂ[X]) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ ‖q.eval (Circle.exp θ : ℂ)‖ ^ p) volume a b := by
  refine Continuous.intervalIntegrable ?_ _ _
  exact Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp

/-- A nonzero polynomial does not vanish on the whole circle. -/
private lemma exists_circle_eval_ne_zero {q : ℂ[X]} (hq : q ≠ 0) :
    ∃ z : Circle, q.eval (z : ℂ) ≠ 0 := by
  by_contra! h
  have : Infinite (Ioc (-π) π) := (Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
  have : Infinite Circle := Infinite.of_injective _ Circle.argEquiv.symm.injective
  refine hq (eq_zero_of_infinite_isRoot q ?_)
  exact (@infinite_range_of_injective Circle ℂ this _ Circle.coe_injective).mono
    (range_subset_iff.2 h)

/-- The norm of a nonzero polynomial is positive. -/
theorem circlePow_eval_pos (hp : 0 < p) {q : ℂ[X]} (hq : q ≠ 0) :
    0 < circlePow p (q.eval ·) := by
  obtain ⟨z, hz⟩ := exists_circle_eval_ne_zero hq
  have hper : Function.Periodic (fun θ : ℝ ↦ ‖q.eval (Circle.exp θ : ℂ)‖ ^ p) (2 * π) :=
    fun θ ↦ by simp only [Circle.periodic_exp θ]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  rw [circlePow, ← h]
  refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    (Continuous.continuousOn (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le))
    (fun _ _ ↦ by positivity)
    ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  rw [Circle.exp_arg]
  exact Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _

/-! ## Polynomials off the circle -/

/-- `q(c z)` has degree at most that of `q`. -/
theorem natDegree_comp_C_mul_X_le (q : ℂ[X]) (c : ℂ) :
    (q.comp (C c * X)).natDegree ≤ q.natDegree :=
  natDegree_comp_le.trans
    ((Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans (mul_one _).le)

/-- The maximum principle: a bound for a polynomial on the circle holds in the disc. -/
theorem norm_eval_le_of_forall_circle {q : ℂ[X]} {M : ℝ} (hq : ∀ w : Circle, ‖q.eval (w : ℂ)‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    q.differentiable.diffContOnCl (fun w hw ↦ ?_) ?_
  · rw [frontier_ball _ one_ne_zero] at hw
    exact hq ⟨w, hw⟩
  · rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]

/-- The value of `q` in terms of the reflected polynomial `z^n q(1/z)`. -/
theorem eval_eq_eval_reflect_mul_pow {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {x : ℂ}
    (hx : x ≠ 0) : q.eval x = (q.reflect n).eval x⁻¹ * x ^ n := by
  have := invertibleOfNonzero hx
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) x n q hq
  rwa [invOf_eq_inv, eval₂_id, eval₂_id, eq_comm] at h

/-- On the circle the reflected polynomial has the modulus of `q` at the conjugate point. -/
theorem norm_eval_reflect_inv {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) (z : Circle) :
    ‖(q.reflect n).eval ((z : ℂ)⁻¹)‖ = ‖q.eval (z : ℂ)‖ := by
  rw [eval_eq_eval_reflect_mul_pow hq z.coe_ne_zero, norm_mul, norm_pow, Circle.norm_coe, one_pow,
    mul_one]

/-- A polynomial of degree at most `n`, bounded by `M` on the circle, is bounded by `M |z|^n`
outside the disc. -/
theorem norm_eval_le_mul_pow_of_forall_circle {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {M : ℝ}
    (hM : ∀ w : Circle, ‖q.eval (w : ℂ)‖ ≤ M) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖q.eval z‖ ≤ M * ‖z‖ ^ n := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz)
  have hcirc (w : Circle) : ‖(q.reflect n).eval (w : ℂ)‖ ≤ M := by
    have h := norm_eval_reflect_inv hq w⁻¹
    rw [Circle.coe_inv, inv_inv] at h
    exact h.trans_le (by rw [← Circle.coe_inv]; exact hM w⁻¹)
  rw [eval_eq_eval_reflect_mul_pow hq hz0, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right (norm_eval_le_of_forall_circle hcirc ?_) (by positivity)
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hz

/-- A polynomial is continuous on the circle. -/
theorem continuous_eval_circleExp (q : ℂ[X]) :
    Continuous fun θ : ℝ ↦ q.eval (Circle.exp θ : ℂ) :=
  q.continuous.comp (continuous_subtypeVal.comp Circle.exp.continuous)

/-! ## The dual function of `z` for the exponent `p` -/

/-- The map `z ↦ |z| ^ (p - 2) z` is continuous for `p > 1`. -/
theorem continuous_norm_rpow_sub_two_mul (hp : 1 < p) :
    Continuous fun x : ℂ ↦ ((‖x‖ ^ (p - 2) : ℝ) : ℂ) * x := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have hb : ∀ y : ℂ, ‖((‖y‖ ^ (p - 2) : ℝ) : ℂ) * y‖ ≤ ‖y‖ ^ (p - 1) := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [Real.rpow_nonneg]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_add_one (norm_ne_zero_iff.2 hy)]
      exact le_of_eq (by ring_nf)
    have ht : Tendsto (fun y : ℂ ↦ ‖y‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have := (continuous_norm (E := ℂ)).rpow_const (p := p - 1) fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using this.tendsto 0
    simpa [ContinuousAt] using squeeze_zero_norm hb ht
  · exact (Complex.continuous_ofReal.continuousAt.comp
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hx)))).mul
      continuousAt_id

/-- The modulus of `|z| ^ (p - 2) z` is `|z| ^ (p - 1)`. -/
theorem norm_norm_rpow_sub_two_mul (hp : 1 < p) (x : ℂ) :
    ‖((‖x‖ ^ (p - 2) : ℝ) : ℂ) * x‖ = ‖x‖ ^ (p - 1) := by
  rcases eq_or_ne x 0 with h | h
  · simp [h, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_add_one (norm_ne_zero_iff.2 h)]
  ring_nf

/-- The pairing of `z` with `|z| ^ (p - 2) z` is `|z| ^ p`. -/
theorem mul_conj_norm_rpow_sub_two_mul (hp : 1 < p) (x : ℂ) :
    x * (starRingEnd ℂ) (((‖x‖ ^ (p - 2) : ℝ) : ℂ) * x) = ((‖x‖ ^ p : ℝ) : ℂ) := by
  have : ‖x‖ ^ p = ‖x‖ ^ (p - 2) * ‖x‖ ^ 2 := by
    rcases eq_or_ne x 0 with h | h
    · simp [h, Real.zero_rpow (by linarith : p ≠ 0)]
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add (norm_pos_iff.2 h)]
    norm_num
  rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj', this]
  push_cast
  ring

/-! ## Arcs and chords -/

/-- A chord of the circle is shorter than the arc. -/
theorem norm_circleExp_sub_le (s t : ℝ) :
    ‖(Circle.exp s : ℂ) - Circle.exp t‖ ≤ |s - t| := by
  have h : (Circle.exp s : ℂ) - Circle.exp t =
      Circle.exp t * (Complex.exp (Complex.I * (s - t : ℝ)) - 1) := by
    rw [mul_sub, mul_one, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Circle.norm_coe, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **Jordan's inequality** for chords: a chord is at least `2 / π` times the shorter arc. -/
theorem abs_le_norm_circleExp_sub_one {t : ℝ} (ht : |t| ≤ π) :
    2 / π * |t| ≤ ‖(Circle.exp t : ℂ) - 1‖ := by
  rw [Circle.coe_exp, mul_comm (t : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
    Real.norm_two, Real.norm_eq_abs]
  have h2 : |t / 2| = |t| / 2 := by rw [abs_div, abs_two]
  have h := Real.mul_le_sin (abs_nonneg (t / 2)) (by linarith)
  have h' : abs (Real.sin (abs (t / 2))) ≤ abs (Real.sin (t / 2)) := by
    rcases abs_choice (t / 2) with e | e <;> simp only [e, Real.sin_neg, abs_neg, le_refl]
  have := (h.trans (le_abs_self _)).trans h'
  rw [h2] at this
  linarith

/-- Each point of the circle is a rotation of any other one by an angle at most `π`. -/
theorem exists_eq_mul_circleExp (z w : Circle) :
    ∃ t : ℝ, |t| ≤ π ∧ z = w * Circle.exp t := by
  refine ⟨Complex.arg (z / w : Circle), Complex.abs_arg_le_pi _, ?_⟩
  rw [Circle.exp_arg, mul_div_cancel]

/-- A point at distance at most `δ` of `z` is `z e^{it}` with `|t| ≤ π δ / 2`. -/
theorem exists_eq_mul_circleExp_of_norm_le {z w : Circle} {δ : ℝ}
    (h : ‖(z : ℂ) - w‖ ≤ δ) : ∃ t : ℝ, |t| ≤ π / 2 * δ ∧ w = z * Circle.exp t := by
  obtain ⟨t, ht, rfl⟩ := exists_eq_mul_circleExp w z
  refine ⟨t, ?_, rfl⟩
  have h1 : ‖(z : ℂ) - (z * Circle.exp t : Circle)‖ = ‖(Circle.exp t : ℂ) - 1‖ := by
    rw [Circle.coe_mul, ← mul_one_sub, norm_mul, Circle.norm_coe, one_mul, norm_sub_rev]
  have h2 := (abs_le_norm_circleExp_sub_one ht).trans (h1 ▸ h)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ π / 2)
  rwa [← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp, one_mul] at h3

/-! ## Roots of unity -/

/-- `e^{2πik/N}` depends only on the class of `k` modulo `N`. -/
theorem circleExp_two_pi_mul_div_emod {N : ℕ} (hN : N ≠ 0) (k : ℤ) :
    Circle.exp (2 * π * ((k % (N : ℤ) : ℤ) : ℝ) / N) = Circle.exp (2 * π * k / N) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [Circle.exp_eq_exp]
  refine ⟨-(k / (N : ℤ)), ?_⟩
  have h : (((k % (N : ℤ) : ℤ)) : ℝ) = k - N * ((k / (N : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_def k N
  rw [h]
  push_cast
  field_simp
  ring

/-- Two different roots of unity of order `N` are at distance at least `4 / N`. -/
theorem four_div_le_norm_circleExp_sub {N : ℕ} (hN : 0 < N) {a b : ℤ}
    (hab : ¬ (N : ℤ) ∣ a - b) :
    4 / (N : ℝ) ≤ ‖(Circle.exp (2 * π * a / N) : ℂ) - Circle.exp (2 * π * b / N)‖ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set d : ℤ := (a - b).bmod N with hd
  have hd0 : d ≠ 0 := fun h ↦ hab (Int.dvd_of_bmod_eq_zero h)
  have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd0
  have hd2 : 2 * |(d : ℝ)| ≤ N := by
    have h1 := Int.le_bmod (x := a - b) hN
    have h2 := Int.bmod_lt (x := a - b) hN
    have h3 : 2 * |d| ≤ (N : ℤ) := by
      rw [← hd] at h1 h2
      rcases abs_cases d with h | h <;> omega
    exact_mod_cast h3
  obtain ⟨m, hm⟩ : (N : ℤ) ∣ a - b - d := Int.dvd_self_sub_bmod
  set t : ℝ := 2 * π * d / N with ht
  have hsplit : Circle.exp (2 * π * a / N) = Circle.exp (2 * π * b / N) * Circle.exp t := by
    rw [← Circle.exp_add, Circle.exp_eq_exp]
    refine ⟨m, ?_⟩
    have h : (a : ℝ) - b - d = N * m := by exact_mod_cast hm
    rw [ht]
    field_simp
    linear_combination h
  have habs : |t| = 2 * π * |(d : ℝ)| / N := by
    rw [ht, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hN']
  have htπ : |t| ≤ π := by
    rw [habs, div_le_iff₀ hN']
    nlinarith [Real.pi_pos]
  have h1 := abs_le_norm_circleExp_sub_one htπ
  have h2 : ‖(Circle.exp (2 * π * a / N) : ℂ) - Circle.exp (2 * π * b / N)‖
      = ‖(Circle.exp t : ℂ) - 1‖ := by
    rw [hsplit, Circle.coe_mul, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul]
  have h3 : 2 / π * |t| = 4 * |(d : ℝ)| / N := by
    rw [habs]
    field_simp
    ring
  rw [h2]
  refine le_trans ?_ h1
  rw [h3]
  gcongr
  linarith

/-- The `l`-th root of unity of order `K + 1`. -/
def unityRoot (K l : ℕ) : Circle := Circle.exp (2 * π * l / (K + 1))

/-- The points of `rootsFamily M` are the roots of unity. -/
theorem rootsFamily_pt (M : ℕ → ℕ) (n : ℕ) (j : Fin (M n + 1)) :
    (rootsFamily M).pt n j = unityRoot (M n) j := rfl

/-- The roots of unity are the powers of the first one. -/
theorem coe_unityRoot (K l : ℕ) :
    (unityRoot K l : ℂ) = Complex.exp (2 * π * Complex.I / (K + 1 : ℕ)) ^ l := by
  rw [unityRoot, Circle.coe_exp, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- `unityRoot K l` is a root of unity of order `K + 1`. -/
theorem coe_unityRoot_pow_succ (K l : ℕ) : (unityRoot K l : ℂ) ^ (K + 1) = 1 := by
  rw [coe_unityRoot, ← pow_mul, mul_comm l, pow_mul,
    (Complex.isPrimitiveRoot_exp _ K.succ_ne_zero).pow_eq_one, one_pow]

/-- The `a`-th power of the `b`-th root is the `b`-th power of the `a`-th one. -/
theorem coe_unityRoot_pow_comm (K a b : ℕ) :
    (unityRoot K a : ℂ) ^ b = (unityRoot K b : ℂ) ^ a := by
  rw [coe_unityRoot, coe_unityRoot, pow_right_comm]

/-- Two different roots of unity of order `K + 1` are at distance at least `4 / (K + 1)`. -/
theorem le_norm_unityRoot_sub (K : ℕ) {j k : Fin (K + 1)} (h : j ≠ k) :
    4 / (K + 1 : ℝ) ≤ ‖(unityRoot K j : ℂ) - unityRoot K k‖ := by
  have hndvd : ¬ ((K + 1 : ℕ) : ℤ) ∣ (j : ℕ) - (k : ℕ) := fun hd ↦ by
    have hj := j.isLt
    have hk := k.isLt
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    exact h (Fin.ext (by omega))
  simpa [unityRoot] using four_div_le_norm_circleExp_sub K.succ_pos hndvd

/-- The roots of unity of order `K + 1` are different. -/
theorem unityRoot_injective (K : ℕ) : Function.Injective fun j : Fin (K + 1) ↦ unityRoot K j := by
  intro j k h
  by_contra hjk
  have h1 := le_norm_unityRoot_sub K hjk
  rw [show unityRoot K j = unityRoot K k from h, sub_self, norm_zero] at h1
  exact h1.not_gt (by positivity)

/-- The orthogonality of the characters of the group of the roots of unity. -/
theorem sum_unityRoot_pow_mul_conj {K a b : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    ∑ j : Fin (K + 1), (unityRoot K j : ℂ) ^ a * (starRingEnd ℂ) ((unityRoot K j : ℂ) ^ b)
      = if a = b then (K + 1 : ℂ) else 0 := by
  set ζ := Complex.exp (2 * π * Complex.I / (K + 1 : ℕ)) with hζdef
  have hζ : IsPrimitiveRoot ζ (K + 1) := Complex.isPrimitiveRoot_exp _ K.succ_ne_zero
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  set w := ζ ^ ((a : ℤ) - b) with hw
  have hterm (j : Fin (K + 1)) :
      (unityRoot K j : ℂ) ^ a * (starRingEnd ℂ) ((unityRoot K j : ℂ) ^ b) = w ^ (j : ℕ) := by
    rw [map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, coe_unityRoot, ← hζdef, hw,
      zpow_sub₀ hζ0, zpow_natCast, zpow_natCast, div_pow, inv_pow, ← div_eq_mul_inv,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Fin.sum_univ_eq_sum_range (w ^ ·)]
  split_ifs with hab
  · simp [hw, hab]
  · have hw1 : w ≠ 1 := by
      rw [hw, Ne, hζ.zpow_eq_one_iff_dvd]
      intro hdvd
      have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    have hwN : w ^ (K + 1) = 1 := by
      rw [hw, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one,
        one_zpow]
    rw [geom_sum_eq hw1, hwN, sub_self, zero_div]

/-! ## Points in an arc -/

/-- The number of points of a finite family in the open arc `(x, x + L)`. -/
def arcCard {ι : Type} (z : ι → Circle) (x L : ℝ) : ℕ :=
  Nat.card {j : ι // ∃ t ∈ Ioo x (x + L), Circle.exp t = z j}

/-- `arcCount` counts the points of the generation in the arc. -/
theorem arcCount_eq_arcCard (Z : TriangularFamily) (n : ℕ) (x L : ℝ) :
    Z.arcCount n x L = arcCard (Z.pt n) x L := by
  rfl

/-- A longer arc contains more points. -/
theorem arcCard_mono {ι : Type} [Finite ι] (z : ι → Circle) {x L x' L' : ℝ} (hx : x' ≤ x)
    (hL : x + L ≤ x' + L') : arcCard z x L ≤ arcCard z x' L' := by
  refine Nat.card_le_card_of_injective
    (Subtype.map id fun j ⟨t, ht, e⟩ ↦ ⟨t, Ioo_subset_Ioo hx hL ht, e⟩) ?_
  exact Subtype.map_injective _ Function.injective_id

/-- The number of points in an arc is periodic in the starting point. -/
theorem arcCard_add_two_pi {ι : Type} (z : ι → Circle) (x L : ℝ) :
    arcCard z (x + 2 * π) L = arcCard z x L := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ⟨?_, ?_⟩)
  · rintro ⟨t, ht, e⟩
    refine ⟨t - 2 * π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [Circle.periodic_exp.sub_eq, e]
  · rintro ⟨t, ht, e⟩
    refine ⟨t + 2 * π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [Circle.periodic_exp, e]

/-- An arc of length `L < N L'` is covered by `N` arcs of length `L'`. -/
theorem arcCard_le_mul {ι : Type} [Finite ι] {z : ι → Circle} {L L' A : ℝ} {N : ℕ}
    (hN : L < N * L') (hA : ∀ x, (arcCard z x L' : ℝ) ≤ A) (x : ℝ) :
    (arcCard z x L : ℝ) ≤ N * A := by
  have hA0 : 0 ≤ A := (Nat.cast_nonneg _).trans (hA x)
  rcases le_or_gt L 0 with hL | hL
  · have : IsEmpty {j : ι // ∃ t ∈ Ioo x (x + L), Circle.exp t = z j} :=
      ⟨fun ⟨_, t, ht, _⟩ ↦ by linarith [ht.1, ht.2]⟩
    rw [arcCard, Nat.card_of_isEmpty, Nat.cast_zero]
    positivity
  have hN0 : (N : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hN
    linarith
  have hNpos : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg _) hN0.symm
  set d := L / N with hd
  have hdpos : 0 < d := div_pos hL hNpos
  have hNd : N * d = L := mul_div_cancel₀ L hN0
  have hdL : d < L' := by
    rw [hd, div_lt_iff₀ hNpos, mul_comm]
    exact hN
  set y : ℕ → ℝ := fun i ↦ x + i * d - (L' - d) / 2 with hy
  have hsub : {j : ι | ∃ t ∈ Ioo x (x + L), Circle.exp t = z j} ⊆
      ⋃ i ∈ Finset.range N, {j : ι | ∃ t ∈ Ioo (y i) (y i + L'), Circle.exp t = z j} := by
    rintro j ⟨t, ht, e⟩
    have h0 : 0 ≤ (t - x) / d := div_nonneg (by linarith [ht.1]) hdpos.le
    have h1 := (le_div_iff₀ hdpos).1 (Nat.floor_le h0)
    have h2 := (div_lt_iff₀ hdpos).1 (Nat.lt_floor_add_one ((t - x) / d))
    have hi : ⌊(t - x) / d⌋₊ < N := by
      rw [Nat.floor_lt h0, div_lt_iff₀ hdpos, hNd]
      linarith [ht.2]
    refine mem_biUnion (Finset.mem_range.2 hi) ⟨t, ⟨?_, ?_⟩, e⟩
    · simp only [hy]
      linarith
    · simp only [hy]
      linarith
  have hcard := (ncard_le_ncard hsub (toFinite _)).trans (Finset.set_ncard_biUnion_le _ _)
  calc (arcCard z x L : ℝ) ≤ ∑ i ∈ Finset.range N, (arcCard z (y i) L' : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ _i ∈ Finset.range N, A := Finset.sum_le_sum fun i _ ↦ hA _
    _ = N * A := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- An arc of length `L` contains at most `L / δ + 1` points of a `δ`-separated family. -/
theorem arcCard_le_of_separated {ι : Type} {z : ι → Circle} {δ L : ℝ} (hδ : 0 < δ)
    (hz : ∀ j k, j ≠ k → δ ≤ ‖(z j : ℂ) - z k‖) (hL : 0 ≤ L) (x : ℝ) :
    (arcCard z x L : ℝ) ≤ L / δ + 1 := by
  have h (j : {j : ι // ∃ t ∈ Ioo x (x + L), Circle.exp t = z j}) := j.property
  choose t ht he using h
  have h0 (j) : 0 ≤ (t j - x) / δ := div_nonneg (by linarith [(ht j).1]) hδ.le
  have hlt (j) : ⌊(t j - x) / δ⌋₊ < ⌊L / δ⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (by linarith [(ht j).2]) hδ.le))
  have hinj : Function.Injective fun j ↦ (⟨_, hlt j⟩ : Fin (⌊L / δ⌋₊ + 1)) := by
    intro j k hjk
    by_contra hne
    have hf : ⌊(t j - x) / δ⌋₊ = ⌊(t k - x) / δ⌋₊ := Fin.mk.inj_iff.1 hjk
    have h1 : δ ≤ |t j - t k| := by
      refine (hz j.val k.val fun e ↦ hne (Subtype.ext e)).trans ?_
      rw [← he j, ← he k]
      exact norm_circleExp_sub_le _ _
    have h2 : |(t j - x) / δ - (t k - x) / δ| < 1 := by
      have a1 := Nat.floor_le (h0 j)
      have a2 := Nat.lt_floor_add_one ((t j - x) / δ)
      have b1 := Nat.floor_le (h0 k)
      have b2 := Nat.lt_floor_add_one ((t k - x) / δ)
      rw [hf] at a1 a2
      rw [abs_lt]
      constructor <;> linarith
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ, div_lt_one hδ] at h2
    exact absurd h1 (not_le.2 h2)
  have hc := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin] at hc
  calc (arcCard z x L : ℝ) ≤ (⌊L / δ⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    _ ≤ L / δ + 1 := by
      gcongr
      exact Nat.floor_le (div_nonneg hL hδ.le)

/-- A `δ`-separated family on the circle has at most `2π / δ + 2` points. -/
theorem card_le_of_separated {ι : Type} [Finite ι] {z : ι → Circle} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ j k, j ≠ k → δ ≤ ‖(z j : ℂ) - z k‖) : (Nat.card ι : ℝ) ≤ 2 * π / δ + 2 := by
  have hsub : (univ : Set ι) ⊆
      {j | ∃ t ∈ Ioo 0 (0 + 2 * π), Circle.exp t = z j} ∪ {j | z j = 1} := by
    intro j _
    rcases eq_or_ne (z j) 1 with h1 | h1
    · exact Or.inr h1
    refine Or.inl ?_
    have harg : Complex.arg (z j) ≠ 0 := fun h ↦ h1 <| by
      rw [← Circle.exp_arg (z j), h, Circle.exp_zero]
    have h2 := Complex.neg_pi_lt_arg (z j)
    have h3 := Complex.arg_le_pi (z j)
    have hpi := Real.pi_pos
    rcases harg.lt_or_gt with h | h
    · refine ⟨Complex.arg (z j) + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Circle.periodic_exp, Circle.exp_arg]
    · exact ⟨Complex.arg (z j), ⟨h, by linarith⟩, Circle.exp_arg _⟩
  have h1 : {j | z j = 1}.ncard ≤ 1 := by
    refine (ncard_le_one (toFinite _)).2 fun j hj k hk ↦ ?_
    by_contra hne
    have := hz j k hne
    rw [show z j = 1 from hj, show z k = 1 from hk, sub_self, norm_zero] at this
    linarith
  have hc : Nat.card ι ≤ arcCard z 0 (2 * π) + 1 := by
    rw [← ncard_univ]
    exact (ncard_le_ncard hsub (toFinite _)).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add_left h1 _))
  have h2 := arcCard_le_of_separated hδ hz Real.two_pi_pos.le 0
  have h3 : (Nat.card ι : ℝ) ≤ arcCard z 0 (2 * π) + 1 := by exact_mod_cast hc
  linarith

/-- An open arc of length `L ≤ 2π` contains at least `N L / 2π - 1` roots of unity of order `N`. -/
theorem le_arcCount_rootsFamily (M : ℕ → ℕ) (n : ℕ) (x : ℝ) {L : ℝ}
    (hL : L ≤ 2 * π) :
    (M n + 1 : ℝ) * L / (2 * π) - 1 ≤ (rootsFamily M).arcCount n x L := by
  set N : ℕ := M n + 1 with hNdef
  have hN : (0 : ℝ) < N := by positivity
  have hN0 : N ≠ 0 := Nat.succ_ne_zero _
  have hNz : (0 : ℤ) < N := by positivity
  set u : ℝ := x * N / (2 * π) with hu
  set v : ℝ := (x + L) * N / (2 * π) with hv
  have hvu : v - u = N * L / (2 * π) := by
    rw [hu, hv]
    ring
  have hvuN : v - u ≤ N := by
    rw [hvu, div_le_iff₀ Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left hL hN.le
  set s : Finset ℤ := Finset.Ioo ⌊u⌋ ⌈v⌉ with hs
  have hmem : ∀ k ∈ s, u < k ∧ (k : ℝ) < v := fun k hk ↦ by
    rw [hs, Finset.mem_Ioo] at hk
    exact ⟨Int.floor_lt.1 hk.1, Int.lt_ceil.1 hk.2⟩
  have hcard : v - u - 1 ≤ (s.card : ℝ) := by
    have h1 : ⌈v⌉ - ⌊u⌋ - 1 ≤ (s.card : ℤ) := by
      rw [hs, Int.card_Ioo]
      exact Int.self_le_toNat _
    have h2 : (⌈v⌉ : ℝ) - ⌊u⌋ - 1 ≤ (s.card : ℝ) := by exact_mod_cast h1
    linarith [Int.le_ceil v, Int.floor_le u]
  have hidx : ∀ k : ℤ, (k % (N : ℤ)).toNat < M n + 1 := fun k ↦ by
    have h1 := Int.emod_lt_of_pos k hNz
    have h2 := Int.emod_nonneg k hNz.ne'
    omega
  have hpt : ∀ k : ℤ, ∀ t : ℝ, t = 2 * π * k / N →
      Circle.exp t = (rootsFamily M).pt n ⟨(k % (N : ℤ)).toNat, hidx k⟩ := fun k t ht ↦ by
    have h3 : (((k % (N : ℤ)).toNat : ℕ) : ℝ) = ((k % (N : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg k hNz.ne')
    have h4 : ((M n : ℝ) + 1) = N := by simp [hNdef]
    simp only [rootsFamily, h3, h4, ht]
    exact (circleExp_two_pi_mul_div_emod hN0 k).symm
  have harc : ∀ k ∈ s, 2 * π * (k : ℝ) / N ∈ Ioo x (x + L) := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := hmem k hk
    rw [hu, div_lt_iff₀ Real.two_pi_pos] at h1
    rw [hv, lt_div_iff₀ Real.two_pi_pos] at h2
    constructor
    · rw [lt_div_iff₀ hN]
      linarith
    · rw [div_lt_iff₀ hN]
      linarith
  let g : s → {j : Fin ((rootsFamily M).m n + 1) //
      ∃ t ∈ Ioo x (x + L), Circle.exp t = (rootsFamily M).pt n j} :=
    fun k ↦ ⟨⟨((k : ℤ) % (N : ℤ)).toNat, hidx k⟩, _, harc k k.property, hpt k _ rfl⟩
  have hg : Function.Injective g := by
    intro k l hkl
    have h1 : ((k : ℤ) % (N : ℤ)).toNat = ((l : ℤ) % (N : ℤ)).toNat :=
      congrArg (fun w ↦ (w.val : ℕ)) hkl
    have h2 : (k : ℤ) % (N : ℤ) = (l : ℤ) % (N : ℤ) := by
      have h3 := Int.emod_nonneg (k : ℤ) hNz.ne'
      have h4 := Int.emod_nonneg (l : ℤ) hNz.ne'
      omega
    obtain ⟨hk1, hk2⟩ := hmem k k.property
    obtain ⟨hl1, hl2⟩ := hmem l l.property
    have h5 : |(l : ℤ) - (k : ℤ)| < (N : ℤ) := by
      have h6 : |((l : ℤ) : ℝ) - ((k : ℤ) : ℝ)| < N := by
        rw [abs_lt]
        constructor <;> linarith
      exact_mod_cast h6
    have h7 := Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd h2) h5
    exact Subtype.ext (by omega)
  have hle := Nat.card_le_card_of_injective g hg
  rw [Nat.card_eq_finsetCard] at hle
  have hle' : (s.card : ℝ) ≤ (rootsFamily M).arcCount n x L := by exact_mod_cast hle
  have hfin : (M n + 1 : ℝ) * L / (2 * π) = v - u := by
    rw [hvu, hNdef]
    push_cast
    ring
  rw [hfin]
  exact hcard.trans hle'

/-- A separated family satisfies `m_n ≤ C n` (p. 244). -/
theorem TriangularFamily.IsSeparated.exists_card_le (hZ : Z.IsSeparated) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (Z.m n + 1 : ℝ) ≤ C * (n + 1) := by
  obtain ⟨ε, hε, h⟩ := hZ
  have hpos : 0 < 2 * π / ε + 2 := by positivity
  refine ⟨max (2 * π / ε + 2) (Z.m 0 + 1), lt_max_of_lt_left hpos, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, zero_add, mul_one]
    exact le_max_right _ _
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc := card_le_of_separated (div_pos hε hn') (h n)
  rw [Nat.card_fin, Nat.cast_add, Nat.cast_one, div_div_eq_mul_div] at hc
  refine hc.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have h1 : 2 * π * n / ε = 2 * π / ε * n := by ring
  have h2 : 0 ≤ 2 * π / ε := by positivity
  rw [h1]
  nlinarith

/-- A separated family has a bounded number of points in the arcs of length `1 / n`. -/
theorem TriangularFamily.IsSeparated.exists_arcCount_le (hZ : Z.IsSeparated) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, (Z.arcCount n x (1 / n) : ℝ) ≤ A := by
  obtain ⟨ε, hε, h⟩ := hZ
  refine ⟨1 / ε + 1, by positivity, fun n hn x ↦ ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc := arcCard_le_of_separated (div_pos hε hn') (h n) (L := 1 / n) (by positivity) x
  rwa [show 1 / (n : ℝ) / (ε / n) = 1 / ε by field_simp] at hc

/-- The points of a generation `n ≥ 1` of a separated family are different. -/
theorem TriangularFamily.IsSeparated.injective_pt (hZ : Z.IsSeparated) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (Z.pt n) := by
  obtain ⟨ε, hε, hsep⟩ := hZ
  intro j k hjk
  by_contra hne
  have h := hsep n j k hne
  rw [hjk, sub_self, norm_zero] at h
  exact h.not_gt (div_pos hε (by exact_mod_cast hn))

/-! ## Three facts used in several modules -/

/-- The mean of `z ^ k` over the circle. -/
theorem integral_circleExp_zpow (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, (Circle.exp θ : ℂ) ^ k = if k = 0 then 2 * π else 0 := by
  have h (θ : ℝ) : (Circle.exp θ : ℂ) ^ k = Complex.exp (k * Complex.I * θ) := by
    rw [Circle.coe_exp, ← Complex.exp_intCast_mul]
    ring_nf
  simp only [h]
  split_ifs with hk
  · simp [hk]
  have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc,
    show (k : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- Weierstrass' theorem for trigonometric polynomials. -/
theorem exists_isTrigPoly_norm_sub_le {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N : ℕ) (u : Circle → ℂ), IsTrigPoly N u ∧ ∀ z : Circle, ‖g z - u z‖ ≤ ε := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set e : AddCircle (2 * π) ≃ₜ Circle := AddCircle.homeomorphCircle' with he
  have hcont : Continuous fun x ↦ g (e x) :=
    hg.comp_continuous (continuous_subtypeVal.comp e.continuous) fun x ↦ by simp
  set G : C(AddCircle (2 * π), ℂ) := ⟨_, hcont⟩ with hG
  have hmem : G ∈ closure (Submodule.span ℂ (range (@AddCircle.fourier (2 * π))) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨f, hf, hd⟩ := Metric.mem_closure_iff.1 hmem ε hε
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  set N := l.support.sup Int.natAbs
  have hsub : l.support ⊆ Finset.Icc (-(N : ℤ)) N := fun k hk ↦ by
    have : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
    rw [Finset.mem_Icc]
    omega
  refine ⟨N, fun z ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, l k * (z : ℂ) ^ k, ⟨l, fun _ ↦ rfl⟩,
    fun z ↦ ?_⟩
  have hz : AddCircle.toCircle (e.symm z) = z := by
    have h (x : AddCircle (2 * π)) : e x = AddCircle.toCircle x := by
      rw [he]
      induction x using QuotientAddGroup.induction_on with
      | H t =>
        rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
        rfl
    rw [← h, e.apply_symm_apply]
  have hfz : f (e.symm z) = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, l k * (z : ℂ) ^ k := by
    rw [← hl, Finsupp.sum_of_support_subset l hsub (fun k a ↦ a • AddCircle.fourier k)
      (fun _ _ ↦ zero_smul _ _),
      sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_eq_mul, AddCircle.fourier_apply, AddCircle.toCircle_zsmul,
      hz, Circle.coe_zpow]
  have h := (ContinuousMap.dist_apply_le_dist (f := G) (g := f) (e.symm z)).trans hd.le
  rwa [dist_eq_norm, hfz, hG, ContinuousMap.coe_mk, e.apply_symm_apply] at h

/-- At most `n` points are zeros of a nonzero polynomial of degree at most `n`. -/
theorem exists_ne_zero_natDegree_le_of_card_le {M n : ℕ} (z : Fin (M + 1) → Circle)
    (h : M + 1 ≤ n) :
    ∃ q : ℂ[X], q ≠ 0 ∧ q.natDegree ≤ n ∧ ∀ j, q.eval (z j : ℂ) = 0 := by
  refine ⟨∏ j, (X - C (z j : ℂ)), (monic_prod_X_sub_C _ _).ne_zero, ?_, fun j ↦ ?_⟩
  · rwa [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-! ## One generation -/

/-- At least `n + 1` different points control the polynomials of degree at most `n`. -/
theorem exists_forall_norm_eval_le_of_injective {M n : ℕ} {z : Fin (M + 1) → Circle}
    (hz : Function.Injective z) (hn : n ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℂ[X], q.natDegree ≤ n → ∀ w : Circle,
      ‖q.eval (w : ℂ)‖ ≤ C * ⨆ j, ‖q.eval (z j : ℂ)‖ := by
  set v : Fin (M + 1) → ℂ := fun j ↦ z j
  have hvi : Set.InjOn v (Finset.univ : Finset (Fin (M + 1))) :=
    (Circle.coe_injective.comp hz).injOn
  have hB (j) : ∃ B : ℝ, ∀ w ∈ sphere (0 : ℂ) 1,
      ‖(Lagrange.basis Finset.univ v j).eval w‖ ≤ B :=
    (isCompact_sphere _ _).exists_bound_of_continuousOn (Polynomial.continuous _).continuousOn
  choose B hB using hB
  have hB0 (j) : 0 ≤ B j := (norm_nonneg _).trans (hB j 1 (by simp))
  have hBs : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ ↦ hB0 j
  refine ⟨∑ j, B j + 1, by linarith, fun q hq w ↦ ?_⟩
  set S := ⨆ j, ‖q.eval (z j : ℂ)‖
  have hle (j) : ‖q.eval (v j)‖ ≤ S :=
    le_ciSup (f := fun j ↦ ‖q.eval (z j : ℂ)‖) (finite_range _).bddAbove j
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hle 0)
  have hdeg : q.degree < (Finset.univ : Finset (Fin (M + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le (hq.trans hn)).trans_lt (by exact_mod_cast M.lt_succ_self)
  have key := congrArg (Polynomial.eval (w : ℂ)) (Lagrange.eq_interpolate hvi hdeg)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at key
  rw [key]
  calc _ ≤ ∑ j, S * B j := by
        refine norm_sum_le_of_le _ fun j _ ↦ ?_
        rw [eval_mul, eval_C, norm_mul]
        exact mul_le_mul (hle j) (hB j _ (by simp)) (norm_nonneg _) hS0
    _ = (∑ j, B j) * S := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ (∑ j, B j + 1) * S := by gcongr; linarith

/-- Under a Marcinkiewicz-Zygmund inequality, a polynomial of degree at most `n` that vanishes on
the generation `n` is zero. -/
private lemma IsMZ.eq_zero_of_forall_eval_eq_zero {p : ℝ≥0∞} (h : IsMZ p Z) (hp : p ≠ 0) {n : ℕ}
    {q : ℂ[X]} (hq : q.natDegree ≤ n) (hz : ∀ j, q.eval (Z.pt n j : ℂ) = 0) : q = 0 := by
  by_contra hq0
  obtain ⟨C, _, hC⟩ := h
  have h := hC n q hq
  split_ifs at h with htop
  · obtain ⟨w, hw⟩ := exists_circle_eval_ne_zero hq0
    have := h w
    simp only [hz, norm_zero, Real.iSup_const_zero, mul_zero] at this
    exact hw (norm_le_zero_iff.1 this)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp htop
    have hd : discretePow Z p.toReal n (q.eval ·) = 0 := by
      simp [discretePow, hz, Real.zero_rpow hpr.ne']
    have := h.2
    rw [hd, mul_zero] at this
    exact (circlePow_eval_pos hpr hq0).not_ge this

/-- "Of course `m_n ≥ n`" (p. 238). -/
theorem IsMZ.le_m {p : ℝ≥0∞} (hp : 1 ≤ p) (h : IsMZ p Z) (n : ℕ) : n ≤ Z.m n := by
  by_contra! hlt
  obtain ⟨q, hq0, hqd, hqz⟩ := exists_ne_zero_natDegree_le_of_card_le (Z.pt n) hlt
  exact hq0 (h.eq_zero_of_forall_eval_eq_zero (zero_lt_one.trans_le hp).ne' hqd hqz)

/-- The points of a generation with `m_n = n` of a Marcinkiewicz-Zygmund family are different. -/
theorem IsMZ.injective_of_m_eq {p : ℝ≥0∞} (hp : 1 ≤ p) (h : IsMZ p Z) {n : ℕ} (hn : Z.m n = n) :
    Function.Injective (Z.pt n) := by
  intro j k hjk
  by_contra hne
  classical
  set s := Finset.univ.image (Z.pt n)
  have hcard : s.card ≤ n := by
    have h1 : s.card ≤ (Finset.univ : Finset (Fin (Z.m n + 1))).card := Finset.card_image_le
    have h2 : s.card ≠ (Finset.univ : Finset (Fin (Z.m n + 1))).card := fun e ↦
      hne (Finset.card_image_iff.1 e (Finset.mem_univ j) (Finset.mem_univ k) hjk)
    rw [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  have h0 := h.eq_zero_of_forall_eval_eq_zero (zero_lt_one.trans_le hp).ne' (n := n)
    (q := ∏ w ∈ s, (X - C (w : ℂ))) (by rwa [natDegree_finsetProd_X_sub_C_eq_card])
    fun i ↦ by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (by simp)
  exact (monic_prod_X_sub_C _ _).ne_zero h0

/-- The normalization of the discrete norm by `1 / (m_n + 1)` is equivalent to the printed one. -/
theorem isMZ_iff_isMZPrinted (hp : 0 < p) :
    IsMZ (ENNReal.ofReal p) Z ↔ IsMZPrinted p Z := by
  have hP : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hPr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hpi := Real.pi_gt_three
  constructor
  · intro h
    have hm (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Z.m n := by
      by_contra! hm
      have h0 : Z.m n = 0 := by omega
      have : Subsingleton (Fin (Z.m n + 1)) := by
        rw [h0]
        exact Fin.subsingleton_one
      refine X_sub_C_ne_zero (Z.pt n 0 : ℂ) (h.eq_zero_of_forall_eval_eq_zero
        (ENNReal.ofReal_pos.2 hp).ne' (n := n) ((natDegree_X_sub_C_le _).trans hn) fun j ↦ ?_)
      rw [Subsingleton.elim j 0, eval_sub, eval_X, eval_C, sub_self]
    obtain ⟨C, hC, hw⟩ := h
    refine ⟨2 * C, by positivity, fun n q hn hq ↦ ?_⟩
    have h := hw n q hq
    rw [ite_eq_right hP, hPr] at h
    simp only [discretePow] at h
    set S := ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ p
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hm1 : (1 : ℝ) ≤ Z.m n := by exact_mod_cast hm n hn
    have hm0 : (0 : ℝ) < Z.m n := by linarith
    constructor
    · refine le_trans ?_ h.1
      rw [show (2 * C)⁻¹ / (Z.m n : ℝ) * S = C⁻¹ * (S / (2 * Z.m n)) by ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hS (by positivity) (by linarith)) (inv_nonneg.2 hC.le)
    · refine h.2.trans ?_
      rw [show 2 * C / (Z.m n : ℝ) * S = 2 * C * (S / Z.m n) by ring]
      exact mul_le_mul (by linarith) (div_le_div_of_nonneg_left hS hm0 (by linarith))
        (div_nonneg hS (by positivity)) (by positivity)
  · rintro ⟨C, hC, hw⟩
    refine ⟨max (2 * C) (2 * π), lt_max_of_lt_right Real.two_pi_pos, fun n q hq ↦ ?_⟩
    rw [ite_eq_right hP, hPr]
    set C' := max (2 * C) (2 * π)
    have h1 : 2 * C ≤ C' := le_max_left _ _
    have h2 : 2 * π ≤ C' := le_max_right _ _
    simp only [discretePow]
    set S := ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ p with hSdef
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 hq)
      have hSc : S / (Z.m 0 + 1) = ‖c‖ ^ p := by
        simp only [hSdef, eval_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        exact mul_div_cancel_left₀ _ (by positivity)
      have hI : circlePow p ((Polynomial.C c).eval ·) = 2 * π * ‖c‖ ^ p := by
        simp [circlePow]
      have hc : 0 ≤ ‖c‖ ^ p := by positivity
      rw [hSc, hI]
      refine ⟨mul_le_mul_of_nonneg_right ?_ hc, mul_le_mul_of_nonneg_right h2 hc⟩
      have : C'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have hm0 : (0 : ℝ) < Z.m n := by
      rcases Nat.eq_zero_or_pos (Z.m n) with h0 | h0
      · have h := (hw n 1 hn (by simp)).2
        rw [show (Z.m n : ℝ) = 0 by exact_mod_cast h0, div_zero, zero_mul] at h
        exact absurd h (circlePow_eval_pos hp one_ne_zero).not_ge
      · exact Nat.cast_pos.2 h0
    have hm1 : (1 : ℝ) ≤ Z.m n := by exact_mod_cast hm0
    have h := hw n q hn hq
    rw [← hSdef] at h
    constructor
    · refine le_trans ?_ h.1
      rw [show C'⁻¹ * (S / (Z.m n + 1)) = C'⁻¹ / (Z.m n + 1) * S by ring]
      refine mul_le_mul_of_nonneg_right ?_ hS
      exact div_le_div₀ (inv_nonneg.2 hC.le) (inv_anti₀ hC (by linarith)) hm0 (by linarith)
    · refine h.2.trans ?_
      rw [show C' * (S / (Z.m n + 1)) = C' / (Z.m n + 1) * S by ring]
      refine mul_le_mul_of_nonneg_right ?_ hS
      rw [div_le_div_iff₀ hm0 (by positivity)]
      nlinarith

/-! ## The auxiliary polynomial -/

/-- The sum of the first `k + 1` powers of `e^{iθ}` is large if `k |θ| ≤ 1 / 2`. -/
private lemma half_le_norm_sum_exp_pow (k : ℕ) {θ : ℝ} (hkθ : (k : ℝ) * |θ| ≤ 1 / 2) :
    ((k + 1 : ℕ) : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range (k + 1), (Circle.exp θ : ℂ) ^ j‖ := by
  have hsum : ‖(∑ j ∈ Finset.range (k + 1), (Circle.exp θ : ℂ) ^ j) - (k + 1 : ℕ)‖ ≤
      (k + 1 : ℕ) * (1 / 2) := by
    have h : (∑ j ∈ Finset.range (k + 1), (Circle.exp θ : ℂ) ^ j) - (k + 1 : ℕ) =
        ∑ j ∈ Finset.range (k + 1), ((Circle.exp θ : ℂ) ^ j - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [h]
    refine (norm_sum_le_of_le _ (n := fun _ ↦ (1 / 2 : ℝ)) fun j hj ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    have he : (Circle.exp θ : ℂ) ^ j = Circle.exp (j * θ) := by
      rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
    have h1 := norm_circleExp_sub_le (j * θ) 0
    rw [Circle.exp_zero, Circle.coe_one, sub_zero, abs_mul, Nat.abs_cast] at h1
    rw [he]
    exact h1.trans ((mul_le_mul_of_nonneg_right hj' (abs_nonneg _)).trans hkθ)
  have := norm_sub_norm_le ((k + 1 : ℕ) : ℂ) (∑ j ∈ Finset.range (k + 1), (Circle.exp θ : ℂ) ^ j)
  rw [Complex.norm_natCast, norm_sub_rev] at this
  linarith

/-- There is a polynomial `a` of degree at most `K`, bounded by `1` on the circle, with `a(1) = 1`,
`|a| ≥ 1/4` on the arc `|θ| ≤ 1 / K`, and `∫ |a|^p ≤ 4π / (K + 1)` for all `p ≥ 1`. -/
theorem exists_localizer (K : ℕ) :
    ∃ a : ℂ[X], a.natDegree ≤ K ∧ a.eval 1 = 1 ∧ (∀ z : Circle, ‖a.eval (z : ℂ)‖ ≤ 1) ∧
      (∀ θ : ℝ, |θ| * K ≤ 1 → 1 / 4 ≤ ‖a.eval (Circle.exp θ : ℂ)‖) ∧
      ∀ p : ℝ, 1 ≤ p → circlePow p (a.eval ·) ≤ 4 * π / (K + 1) := by
  set k := K / 2
  set D : ℂ[X] := ∑ j ∈ Finset.range (k + 1), X ^ j with hD
  set c : ℂ := ((k + 1 : ℕ) : ℂ)⁻¹ with hc
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hcn : ‖c‖ = ((k + 1 : ℕ) : ℝ)⁻¹ := by rw [hc, norm_inv, Complex.norm_natCast]
  have hDev (w : ℂ) : D.eval w = ∑ j ∈ Finset.range (k + 1), w ^ j := by
    simp only [hD, eval_finsetSum, eval_pow, eval_X]
  have hb (z : Circle) : ‖c * D.eval (z : ℂ)‖ ≤ 1 := by
    have h : ‖D.eval (z : ℂ)‖ ≤ (k + 1 : ℕ) := by
      rw [hDev]
      refine (norm_sum_le _ _).trans_eq ?_
      simp [Circle.norm_coe]
    rw [norm_mul, hcn, inv_mul_le_one₀ hk1]
    exact h
  have ha (w : ℂ) : ((C c * D) ^ 2).eval w = (c * D.eval w) ^ 2 := by
    rw [eval_pow, eval_mul, eval_C]
  refine ⟨(C c * D) ^ 2, ?_, ?_, fun z ↦ ?_, fun θ hθ ↦ ?_, fun p hp ↦ ?_⟩
  · have hDd : D.natDegree ≤ k := natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      (natDegree_X_pow_le j).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
    refine natDegree_pow_le.trans ?_
    have := (natDegree_C_mul_le c D).trans hDd
    omega
  · have h1 : c * D.eval 1 = 1 := by
      simp only [hDev, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hc]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero)
    rw [ha, h1, one_pow]
  · rw [ha, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hb z)
  · have hkθ : (k : ℝ) * |θ| ≤ 1 / 2 := by
      have h2 : (2 : ℝ) * k ≤ K := by exact_mod_cast (show 2 * k ≤ K by omega)
      nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg θ)]
    have hhalf : 1 / 2 ≤ ‖c * D.eval (Circle.exp θ : ℂ)‖ := by
      rw [norm_mul, hcn, hDev, le_inv_mul_iff₀ hk1, mul_one_div]
      exact half_le_norm_sum_exp_pow k hkθ
    rw [ha, norm_pow]
    nlinarith
  · have hDint : ∫ θ in (0 : ℝ)..2 * π, ‖D.eval (Circle.exp θ : ℂ)‖ ^ 2 =
        2 * π * (k + 1 : ℕ) := by
      have hcoeff (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : ‖D.coeff j‖ ^ 2 = 1 := by
        rw [hD, finsetSum_coeff]
        simp only [coeff_X_pow, Finset.sum_ite_eq, ite_eq_left hj, norm_one, one_pow]
      have hdeg : D.natDegree < k + 1 := Nat.lt_succ_of_le <|
        natDegree_sum_le_of_forall_le _ _ fun j hj ↦
          (natDegree_X_pow_le j).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
      have h := circlePow_two_eval hdeg
      rw [Finset.sum_congr rfl hcoeff, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one] at h
      simpa only [circlePow, Real.rpow_two] using h
    have hle : circlePow p (((C c * D) ^ 2).eval ·) ≤
        ∫ θ in (0 : ℝ)..2 * π, ‖c‖ ^ 2 * ‖D.eval (Circle.exp θ : ℂ)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (intervalIntegrable_norm_eval_rpow (zero_le_one.trans hp) _ _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ ↦ ?_
      dsimp only
      rw [ha, norm_pow, ← mul_pow, ← norm_mul]
      refine (Real.rpow_le_rpow_of_exponent_ge' (by positivity)
        (pow_le_one₀ (norm_nonneg _) (hb _)) zero_le_one hp).trans_eq (Real.rpow_one _)
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul, hDint, hcn]
    have h2 : (K : ℝ) + 1 ≤ 2 * (k + 1 : ℕ) := by
      exact_mod_cast (show K + 1 ≤ 2 * (k + 1) by omega)
    rw [show (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 * (2 * π * (k + 1 : ℕ)) = 2 * π / (k + 1 : ℕ) by
      field_simp, div_le_div_iff₀ hk1 (by positivity)]
    nlinarith [Real.pi_pos]

end MZ
