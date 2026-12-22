/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.DirichletSineSum

/-!
# There are no minimal families for `p = 1` and `p = ∞` (M06)

Theorem 5, by averaging the interpolation operators over the rotations.

## Implementation notes

The printed proof takes a limit of projections `L¹ → 𝒫_n` and uses that there is no projection
onto `H¹`. Here the interpolation operators are averaged over the rotations, which gives the
partial sums of the Fourier series, and an explicit test function finishes the proof. The limit
and the separation of the points are not used.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {Z : TriangularFamily}

/-- The Laurent polynomial with coefficients `c k`, `|k| ≤ n`. -/
private def laurent (n : ℕ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * z ^ k

/-- The Lagrange interpolant of `u` at the points of the generation `n`. -/
private def interp (Z : TriangularFamily) (n : ℕ) (u : ℂ → ℂ) : ℂ[X] :=
  Lagrange.interpolate Finset.univ (fun j ↦ (Z.pt n j : ℂ)) (fun j ↦ u (Z.pt n j))

/-- The points of an injective generation, as complex numbers, are different. -/
private lemma injOn_pt {n : ℕ} (h : Function.Injective (Z.pt n)) :
    Set.InjOn (fun j ↦ (Z.pt n j : ℂ)) (Finset.univ : Finset (Fin (Z.m n + 1))) :=
  fun _ _ _ _ hab ↦ h (Circle.coe_injective hab)

/-- The interpolant has degree less than `n + 1` when `m_n = n`. -/
private lemma degree_interp_lt {n : ℕ} (h : Function.Injective (Z.pt n)) (hm : Z.m n = n)
    (u : ℂ → ℂ) : (interp Z n u).degree < (n + 1 : ℕ) := by
  have := Lagrange.degree_interpolate_lt (fun j ↦ u (Z.pt n j)) (injOn_pt h)
  refine this.trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin]
  exact congrArg (fun k : ℕ ↦ ((k + 1 : ℕ) : WithBot ℕ)) hm

/-- The interpolant has degree at most `n` when `m_n = n`. -/
private lemma natDegree_interp_le {n : ℕ} (h : Function.Injective (Z.pt n)) (hm : Z.m n = n)
    (u : ℂ → ℂ) : (interp Z n u).natDegree ≤ n := by
  rcases eq_or_ne (interp Z n u) 0 with h0 | h0
  · simp [h0]
  · exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2 (degree_interp_lt h hm u))

/-- The interpolant takes the prescribed values at the points. -/
private lemma eval_interp_pt {n : ℕ} (h : Function.Injective (Z.pt n)) (u : ℂ → ℂ)
    (j : Fin (Z.m n + 1)) : (interp Z n u).eval (Z.pt n j : ℂ) = u (Z.pt n j) :=
  Lagrange.eval_interpolate_at_node (fun j ↦ u (Z.pt n j)) (injOn_pt h) (Finset.mem_univ j)

/-- Interpolation reproduces the monomials of degree at most `n`. -/
private lemma interp_pow {n k : ℕ} (h : Function.Injective (Z.pt n)) (hm : Z.m n = n)
    (hk : k ≤ n) : interp Z n (fun z ↦ z ^ (k : ℤ)) = X ^ k := by
  refine (Lagrange.eq_interpolate_of_eval_eq _ (injOn_pt h) ?_ fun j _ ↦ ?_).symm
  · rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (Nat.lt_succ_of_le (hk.trans hm.ge))
  · simp only [eval_pow, eval_X, zpow_natCast]

/-- The interpolant of a rotated Laurent polynomial. -/
private lemma interp_rotate (Z : TriangularFamily) (n : ℕ) (c : ℤ → ℂ) (e : ℂ) :
    interp Z n (fun z ↦ laurent n c (e * z)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (c k * e ^ k) • interp Z n (fun z ↦ z ^ k) := by
  have : (fun j ↦ laurent n c (e * (Z.pt n j : ℂ))) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (c k * e ^ k) • fun j ↦ (Z.pt n j : ℂ) ^ k := by
    funext j
    simp only [laurent, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_zpow, mul_assoc]
  simp only [interp, this, map_sum, map_smul]

/-- The value of the interpolant of a rotated Laurent polynomial. -/
private lemma eval_interp_rotate (Z : TriangularFamily) (n : ℕ) (c : ℤ → ℂ) (e w : ℂ) :
    (interp Z n (fun z ↦ laurent n c (e * z))).eval w =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * e ^ k * (interp Z n (fun z ↦ z ^ k)).eval w := by
  simp only [interp_rotate, eval_finsetSum, eval_smul, smul_eq_mul]

/-- The interpolants of the rotations depend continuously on the angles. -/
private lemma continuous_eval_interp_rotate (Z : TriangularFamily) (n : ℕ) (c : ℤ → ℂ)
    {T : Type*} [TopologicalSpace T] {a b : T → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t : T ↦ (interp Z n (fun z ↦ laurent n c (Circle.exp (a t) * z))).eval
      (Circle.exp (b t) : ℂ) := by
  simp only [eval_interp_rotate]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  have he : Continuous fun t ↦ (Circle.exp (a t) : ℂ) := by fun_prop
  have hf : Continuous fun t ↦ (Circle.exp (b t) : ℂ) := by fun_prop
  exact (continuous_const.mul (he.zpow₀ k fun t ↦ Or.inl (Circle.coe_ne_zero _))).mul
    ((Polynomial.continuous _).comp hf)

/-- **Averaging lemma**: the mean over the rotations of the interpolation operators is the partial
sum of the Fourier series. -/
private lemma integral_eval_interp {n : ℕ} (h : Function.Injective (Z.pt n)) (hm : Z.m n = n)
    (c : ℤ → ℂ) (z : ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, (interp Z n (fun w ↦ laurent n c (Circle.exp θ * w))).eval
        ((Circle.exp θ : ℂ)⁻¹ * z) =
      2 * π * ∑ k ∈ Finset.Icc (0 : ℤ) n, c k * z ^ k := by
  set P : ℤ → ℂ[X] := fun k ↦ interp Z n (fun w ↦ w ^ k)
  have hexp : ∀ θ : ℝ, (interp Z n (fun w ↦ laurent n c (Circle.exp θ * w))).eval
        ((Circle.exp θ : ℂ)⁻¹ * z) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ l ∈ Finset.range (n + 1),
        c k * (P k).coeff l * z ^ l * (Circle.exp θ : ℂ) ^ (k - l) := fun θ ↦ by
    rw [eval_interp_rotate]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdeg : (P k).natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_interp_le h hm _)
    change c k * _ * (P k).eval _ = _
    rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [zpow_sub₀ (Circle.coe_ne_zero _), zpow_natCast (Circle.exp θ : ℂ), mul_pow, inv_pow]
    ring
  have hcont : ∀ (a : ℂ) (j : ℤ), IntervalIntegrable
      (fun θ : ℝ ↦ a * (Circle.exp θ : ℂ) ^ j) volume 0 (2 * π) := fun a j ↦ by
    have he : Continuous fun θ ↦ (Circle.exp θ : ℂ) := by fun_prop
    exact (continuous_const.mul
      (he.zpow₀ j fun t ↦ Or.inl (Circle.coe_ne_zero _))).intervalIntegrable _ _
  have hsum : ∀ k : ℤ, IntervalIntegrable (fun θ : ℝ ↦ ∑ l ∈ Finset.range (n + 1),
      c k * (P k).coeff l * z ^ l * (Circle.exp θ : ℂ) ^ (k - l)) volume 0 (2 * π) := fun k ↦ by
    simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum (Finset.range (n + 1)) fun (l : ℕ) _ ↦ hcont _ (k - l)
  have hint : ∀ k ∈ Finset.Icc (-(n : ℤ)) n,
      ∫ θ in (0 : ℝ)..2 * π, ∑ l ∈ Finset.range (n + 1),
        c k * (P k).coeff l * z ^ l * (Circle.exp θ : ℂ) ^ (k - l) =
      if 0 ≤ k then 2 * π * (c k * z ^ k) else 0 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [intervalIntegral.integral_finsetSum fun l _ ↦ hcont _ _]
    simp only [intervalIntegral.integral_const_mul, integral_circleExp_zpow, sub_eq_zero]
    split_ifs with hk0
    · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      have hd : d ≤ n := by lia
      have hPd : P d = X ^ d := interp_pow h hm hd
      rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.2 (by lia))]
      · rw [hPd, coeff_X_pow_self, ite_eq_left rfl, zpow_natCast]
        push_cast
        ring
      · intro l _ hl
        rw [ite_eq_right (by lia), Complex.ofReal_zero, mul_zero]
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right (by lia), Complex.ofReal_zero, mul_zero]
  simp only [hexp]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hsum k, Finset.sum_congr rfl hint,
    ← Finset.sum_filter, Finset.mul_sum]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  lia

/-- A symmetric sum over the integers, in pairs `±j`. -/
private lemma sum_Icc_int (f : ℤ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, f k =
      f 0 + ∑ j ∈ Finset.Icc 1 n, (f j + f (-j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      lia
    rw [h, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; lia),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), ih,
      Finset.sum_Icc_succ_top (by lia)]
    push_cast
    ring

/-- The sum of `1 / k`, `0 ≤ k ≤ n`, is the harmonic number. -/
private lemma sum_Icc_inv (n : ℕ) : ∑ k ∈ Finset.Icc (0 : ℤ) n, ((k : ℂ))⁻¹ = (harmonic n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Finset.Icc (0 : ℤ) (n + 1 : ℕ) = insert ((n : ℤ) + 1) (Finset.Icc (0 : ℤ) n) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      lia
    rw [h, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), ih, harmonic_succ]
    push_cast
    ring

/-- The test function `∑_{1 ≤ |k| ≤ n} z ^ k / k` is bounded on the circle, uniformly in `n`. -/
private lemma norm_laurent_inv_le (n : ℕ) (z : Circle) :
    ‖laurent n (fun k ↦ (k : ℂ)⁻¹) z‖ ≤ 2 * (1 + 2 * π) := by
  obtain ⟨θ, -, hθ⟩ := exists_eq_mul_circleExp z 1
  rw [one_mul] at hθ
  have h : laurent n (fun k ↦ (k : ℂ)⁻¹) z =
      2 * Complex.I * ((∑ j ∈ Finset.Icc 1 n, Real.sin (j * θ) / j : ℝ) : ℂ) := by
    rw [laurent, sum_Icc_int, Int.cast_zero, inv_zero, zero_mul, zero_add, Complex.ofReal_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (z : ℂ) ^ (j : ℤ) = Complex.exp (((j * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hθ, Circle.coe_exp, ← Complex.exp_intCast_mul]
      push_cast
      ring_nf
    rw [zpow_neg, h1, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_div, Complex.ofReal_sin]
    push_cast
    ring
  rw [h, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (TauCeti.abs_sum_Icc_sin_div_le n θ) (by norm_num)

/-- The harmonic numbers are not bounded. -/
private lemma exists_lt_harmonic (M : ℝ) : ∃ n : ℕ, M < (harmonic n : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp M)
  refine ⟨n, lt_of_lt_of_le ?_ (log_add_one_le_harmonic n)⟩
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  push_cast
  linarith

/-- The Fejér kernel. -/
private def fejerCoeff (n : ℕ) (k : ℤ) : ℂ := 1 - |(k : ℂ).re| / (n + 1)

/-- The sum of the powers `z ^ k`, `|k| ≤ n`. -/
private lemma laurent_one_eq (n : ℕ) (z : ℂ) :
    laurent n (fun _ ↦ 1) z = 1 + ∑ j ∈ Finset.Icc 1 n, (z ^ (j : ℤ) + z ^ (-(j : ℤ))) := by
  rw [laurent, sum_Icc_int]
  simp

/-- `(n + 1)` times the Fejér kernel is the squared modulus of `∑_{l ≤ n} z ^ l`. -/
private lemma sum_fejer_eq (n : ℕ) (z : Circle) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((n + 1 - k.natAbs : ℕ) : ℂ) * (z : ℂ) ^ k =
      (∑ l ∈ Finset.range (n + 1), (z : ℂ) ^ l) *
        (∑ l ∈ Finset.range (n + 1), (z : ℂ)⁻¹ ^ l) := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ),
          ((n + 1 + 1 - k.natAbs : ℕ) : ℂ) * (z : ℂ) ^ k =
        (∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((n + 1 - k.natAbs : ℕ) : ℂ) * (z : ℂ) ^ k) +
          laurent (n + 1) (fun _ ↦ 1) z := by
      have hsub : Finset.Icc (-(n : ℤ)) n ⊆ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) :=
        Finset.Icc_subset_Icc (by lia) (by lia)
      have h0 : ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((n + 1 - k.natAbs : ℕ) : ℂ) * (z : ℂ) ^ k =
          ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ),
            ((n + 1 - k.natAbs : ℕ) : ℂ) * (z : ℂ) ^ k := by
        refine Finset.sum_subset hsub fun k hk hk' ↦ ?_
        rw [Finset.mem_Icc] at hk hk'
        rw [show n + 1 - k.natAbs = 0 by lia, Nat.cast_zero, zero_mul]
      rw [h0, laurent, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [show n + 1 + 1 - k.natAbs = n + 1 - k.natAbs + 1 by lia]
      push_cast
      ring
    have hD : laurent (n + 1) (fun _ ↦ 1) z =
        1 + (z : ℂ) ^ (n + 1) * (∑ l ∈ Finset.range (n + 1), (z : ℂ)⁻¹ ^ l) +
          (z : ℂ)⁻¹ ^ (n + 1) * (∑ l ∈ Finset.range (n + 1), (z : ℂ) ^ l) := by
      have key : ∀ w : ℂ, w ≠ 0 → w ^ (n + 1) * (∑ l ∈ Finset.range (n + 1), w⁻¹ ^ l) =
          ∑ j ∈ Finset.Icc 1 (n + 1), w ^ j := fun w hw ↦ by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
          ← Finset.sum_range_reflect (fun k ↦ w ^ (1 + k))]
        refine Finset.sum_congr (by simp) fun l hl ↦ ?_
        rw [Finset.mem_range] at hl
        rw [inv_pow, ← pow_sub₀ w hw (by lia)]
        congr 1
        lia
      have key' := key (z : ℂ)⁻¹ (inv_ne_zero hz)
      rw [inv_inv] at key'
      rw [key _ hz, key', laurent_one_eq, Finset.sum_add_distrib, ← add_assoc]
      simp only [zpow_neg, zpow_natCast, inv_pow]
    rw [hstep, ih, hD, Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ (fun l ↦ (z : ℂ)⁻¹ ^ l) (n + 1)]
    have h1 : (z : ℂ) ^ (n + 1) * (z : ℂ)⁻¹ ^ (n + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    linear_combination -h1

/-- The Fejér kernel is nonnegative on the circle. -/
private lemma laurent_fejer_eq_norm (n : ℕ) (z : Circle) :
    laurent n (fejerCoeff n) z = (‖laurent n (fejerCoeff n) z‖ : ℂ) := by
  have h : laurent n (fejerCoeff n) z =
      ((Complex.normSq (∑ l ∈ Finset.range (n + 1), (z : ℂ) ^ l) / (n + 1) : ℝ) : ℂ) := by
    have hconj : (∑ l ∈ Finset.range (n + 1), (z : ℂ)⁻¹ ^ l) =
        (starRingEnd ℂ) (∑ l ∈ Finset.range (n + 1), (z : ℂ) ^ l) := by
      rw [map_sum, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
      simp only [map_pow]
    rw [Complex.ofReal_div, ← Complex.mul_conj, ← hconj, ← sum_fejer_eq, laurent,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk' : k.natAbs ≤ n + 1 := by lia
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    rw [fejerCoeff, Complex.intCast_re, ← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_sub hk']
    push_cast
    field_simp
  rw [h, Complex.norm_real, Real.norm_of_nonneg]
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

/-- The mean of the Fejér kernel is `1`. -/
private lemma circlePow_laurent_fejer (n : ℕ) :
    circlePow 1 (laurent n (fejerCoeff n)) = 2 * π := by
  have hcont : ∀ k : ℤ, IntervalIntegrable
      (fun θ : ℝ ↦ fejerCoeff n k * (Circle.exp θ : ℂ) ^ k) volume 0 (2 * π) := fun k ↦ by
    have he : Continuous fun θ ↦ (Circle.exp θ : ℂ) := by fun_prop
    exact (continuous_const.mul
      (he.zpow₀ k fun t ↦ Or.inl (Circle.coe_ne_zero _))).intervalIntegrable _ _
  have h : ∫ θ in (0 : ℝ)..2 * π, laurent n (fejerCoeff n) (Circle.exp θ) = 2 * π := by
    simp only [laurent]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hcont k]
    simp only [intervalIntegral.integral_const_mul, integral_circleExp_zpow,
      apply_ite Complex.ofReal, Complex.ofReal_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' _ (0 : ℤ), ite_eq_left (by simp)]
    simp [fejerCoeff]
  rw [intervalIntegral.integral_congr (g := fun θ ↦ (‖laurent n (fejerCoeff n) (Circle.exp θ)‖ : ℂ))
    fun θ _ ↦ laurent_fejer_eq_norm n _, intervalIntegral.integral_ofReal] at h
  simp only [circlePow, Real.rpow_one]
  exact_mod_cast h

/-- The analytic part of the Fejér kernel, on the circle. -/
private def fejerPart (n : ℕ) (φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) n, fejerCoeff n k * (Circle.exp φ : ℂ) ^ k

/-- The analytic part of the Fejér kernel is continuous. -/
private lemma continuous_fejerPart (n : ℕ) : Continuous (fejerPart n) := by
  have he : Continuous fun θ ↦ (Circle.exp θ : ℂ) := by fun_prop
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul
    (he.zpow₀ k fun t ↦ Or.inl (Circle.coe_ne_zero _))

/-- Under the inequality for `p = 1`, the analytic parts of the Fejér kernels are bounded in
`L¹`: average the bound for the interpolants of the rotated kernels over the rotations. -/
private lemma integral_norm_fejerPart_le {C : ℝ} (hMZ : IsMZWith 1 C Z) {n : ℕ}
    (hinj : Function.Injective (Z.pt n)) (hm : Z.m n = n) :
    ∫ φ in (0 : ℝ)..2 * π, ‖fejerPart n φ‖ ≤ C := by
  -- the bound for the interpolants of the rotated Fejér kernels
  set F : ℝ → ℝ → ℝ := fun θ φ ↦ ‖(interp Z n (fun w ↦ laurent n (fejerCoeff n)
    (Circle.exp θ * w))).eval (Circle.exp φ : ℂ)‖ with hF
  have hFc : Continuous (Function.uncurry F) :=
    (continuous_eval_interp_rotate Z n (fejerCoeff n) continuous_fst continuous_snd
      ).norm
  have hrot : ∀ θ : ℝ, ∫ φ in (0 : ℝ)..2 * π, F θ φ ≤
      C * ((∑ j, ‖laurent n (fejerCoeff n) (Circle.exp θ * Z.pt n j)‖) / (n + 1)) := fun θ ↦ by
    have h := (hMZ n _ (natDegree_interp_le hinj hm
      (fun w ↦ laurent n (fejerCoeff n) (Circle.exp θ * w))))
    rw [ite_eq_right ENNReal.one_ne_top] at h
    have h2 := h.2
    simp only [ENNReal.toReal_one, circlePow, discretePow, Real.rpow_one, eval_interp_pt hinj,
      hm] at h2
    refine h2.trans_eq ?_
    congr 3
  have hintK : ∀ w : Circle, IntervalIntegrable
      (fun θ : ℝ ↦ ‖laurent n (fejerCoeff n) (Circle.exp θ * w)‖) volume 0 (2 * π) := fun w ↦ by
    refine Continuous.intervalIntegrable ?_ _ _
    have he : Continuous fun θ ↦ (Circle.exp θ : ℂ) * w := by fun_prop
    exact (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      (he.zpow₀ k fun t ↦ Or.inl (mul_ne_zero (Circle.coe_ne_zero _)
        (Circle.coe_ne_zero _)))).norm
  have hK : ∀ w : Circle, ∫ θ in (0 : ℝ)..2 * π,
      ‖laurent n (fejerCoeff n) (Circle.exp θ * w)‖ = 2 * π := fun w ↦ by
    have h := circlePow_mul_left 1 (laurent n (fejerCoeff n)) w
    rw [circlePow_laurent_fejer] at h
    simp only [circlePow, Real.rpow_one] at h
    simpa only [mul_comm] using h
  have hFθ : Continuous fun θ ↦ ∫ φ in (0 : ℝ)..2 * π, F θ φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
  have hdouble : ∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, F θ φ ≤ 2 * π * C := by
    have hi : IntervalIntegrable (fun θ : ℝ ↦
        ∑ j, ‖laurent n (fejerCoeff n) (Circle.exp θ * Z.pt n j)‖) volume 0 (2 * π) := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
        fun j _ ↦ hintK (Z.pt n j)
    refine (intervalIntegral.integral_mono_on (by positivity) (hFθ.intervalIntegrable _ _)
      ((hi.div_const _).const_mul _) fun θ _ ↦ hrot θ).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_finsetSum fun j _ ↦ hintK (Z.pt n j)]
    simp only [hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm, nsmul_eq_mul]
    push_cast
    field_simp
  have hSc := continuous_fejerPart n
  set S : ℝ → ℂ := fejerPart n
  have hsub : Continuous (Function.uncurry fun φ θ : ℝ ↦ F θ (φ - θ)) :=
    hFc.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))
  have hSle : ∀ φ : ℝ, 2 * π * ‖S φ‖ ≤ ∫ θ in (0 : ℝ)..2 * π, F θ (φ - θ) := fun φ ↦ by
    have h := integral_eval_interp hinj hm (fejerCoeff n) (Circle.exp φ : ℂ)
    have h' := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun θ : ℝ ↦ (interp Z n (fun w ↦ laurent n (fejerCoeff n)
        (Circle.exp θ * w))).eval ((Circle.exp θ : ℂ)⁻¹ * Circle.exp φ))
      (by positivity : (0 : ℝ) ≤ 2 * π)
    rw [h, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le] at h'
    refine h'.trans_eq (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    simp only [hF, sub_eq_neg_add, Circle.exp_add, Circle.exp_neg, Circle.coe_mul,
      Circle.coe_inv]
  have h1 : ∫ φ in (0 : ℝ)..2 * π, 2 * π * ‖S φ‖ ≤
      ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, F θ (φ - θ) :=
    intervalIntegral.integral_mono_on (by positivity)
      ((continuous_const.mul hSc.norm).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hsub _ _
        ).intervalIntegrable _ _) fun φ _ ↦ hSle φ
  have h2 : ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, F θ (φ - θ) =
      ∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, F θ φ := by
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
    · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hper : Function.Periodic (F θ) (2 * π) := fun φ ↦ by
        simp only [hF, Circle.periodic_exp φ]
      have h3 := hper.intervalIntegral_add_eq (-θ) 0
      rw [zero_add] at h3
      change ∫ φ in (0 : ℝ)..2 * π, F θ (φ - θ) = _
      rw [intervalIntegral.integral_comp_sub_right (F θ), ← h3]
      congr 1 <;> ring
    · rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      exact (hsub.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_const_mul, h2] at h1
  exact le_of_mul_le_mul_left (h1.trans hdouble) (by positivity)

/-- The pairing of the analytic part of the Fejér kernel with the test function. -/
private lemma integral_fejerPart_mul_laurent_inv (n : ℕ) :
    ∫ φ in (0 : ℝ)..2 * π,
        fejerPart n φ * laurent n (fun k ↦ (k : ℂ)⁻¹) ((Circle.exp φ)⁻¹ : Circle) =
      2 * π * ∑ k ∈ Finset.Icc (0 : ℤ) n, fejerCoeff n k * (k : ℂ)⁻¹ := by
  have hcont : ∀ (a : ℂ) (j : ℤ), IntervalIntegrable
      (fun θ : ℝ ↦ a * (Circle.exp θ : ℂ) ^ j) volume 0 (2 * π) := fun a j ↦ by
    have he : Continuous fun θ ↦ (Circle.exp θ : ℂ) := by fun_prop
    exact (continuous_const.mul
      (he.zpow₀ j fun t ↦ Or.inl (Circle.coe_ne_zero _))).intervalIntegrable _ _
  have hexp : ∀ φ : ℝ, fejerPart n φ * laurent n (fun k ↦ (k : ℂ)⁻¹) ((Circle.exp φ)⁻¹ : Circle) =
      ∑ k ∈ Finset.Icc (0 : ℤ) n, ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        fejerCoeff n k * (j : ℂ)⁻¹ * (Circle.exp φ : ℂ) ^ (k - j) := fun φ ↦ by
    simp only [fejerPart, laurent, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zpow_sub₀ (Circle.coe_ne_zero _), Circle.coe_inv, inv_zpow]
    ring
  have hsum : ∀ k : ℤ, IntervalIntegrable (fun φ : ℝ ↦ ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
      fejerCoeff n k * (j : ℂ)⁻¹ * (Circle.exp φ : ℂ) ^ (k - j)) volume 0 (2 * π) := fun k ↦ by
    simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum (Finset.Icc (-(n : ℤ)) n) fun (j : ℤ) _ ↦ hcont _ (k - j)
  simp only [hexp]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hsum k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hcont _ _]
  simp only [intervalIntegral.integral_const_mul, integral_circleExp_zpow, sub_eq_zero,
    apply_ite Complex.ofReal, Complex.ofReal_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Icc.2 (by lia))]
  push_cast
  ring

/-- The value of the pairing: a harmonic number minus a bounded term. -/
private lemma sum_fejerCoeff_mul_inv (n : ℕ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) n, fejerCoeff n k * (k : ℂ)⁻¹ =
      (((harmonic n : ℝ) - n / (n + 1) : ℝ) : ℂ) := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hterm : ∀ k ∈ Finset.Icc (0 : ℤ) n, fejerCoeff n k * (k : ℂ)⁻¹ =
      (k : ℂ)⁻¹ - if k = 0 then 0 else ((n : ℂ) + 1)⁻¹ := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    split_ifs with h0
    · simp [h0]
    have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 h0
    rw [fejerCoeff, Complex.intCast_re, abs_of_nonneg (by exact_mod_cast hk.1),
      Complex.ofReal_intCast]
    field_simp
  have hcard : ∑ k ∈ Finset.Icc (0 : ℤ) n, (if k = 0 then 0 else ((n : ℂ) + 1)⁻¹) =
      n * ((n : ℂ) + 1)⁻¹ := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_Icc.2 (by lia)), Int.card_Icc,
      show ((n : ℤ) + 1 - 0).toNat - 1 = n by lia]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_Icc_inv, hcard]
  push_cast
  ring

/-- **Theorem 5.** There are no minimal Marcinkiewicz-Zygmund families (`m_n = n`) for `p = 1`. -/
theorem theorem5 (hm : ∀ n, Z.m n = n) : ¬ IsMZ 1 Z := by
  rintro ⟨C, hC, hMZ⟩
  obtain ⟨n, hn⟩ := exists_lt_harmonic (C * (2 * (1 + 2 * π)) + 1)
  have hinj : Function.Injective (Z.pt n) :=
    IsMZ.injective_of_m_eq le_rfl ⟨C, hC, hMZ⟩ (hm n)
  set G : ℝ := 2 * (1 + 2 * π)
  have hSc := continuous_fejerPart n
  set S : ℝ → ℂ := fejerPart n
  have hSint : ∫ φ in (0 : ℝ)..2 * π, ‖S φ‖ ≤ C :=
    integral_norm_fejerPart_le hMZ hinj (hm n)
  have hpair : ∫ φ in (0 : ℝ)..2 * π,
        S φ * laurent n (fun k ↦ (k : ℂ)⁻¹) ((Circle.exp φ)⁻¹ : Circle) =
      2 * π * ∑ k ∈ Finset.Icc (0 : ℤ) n, fejerCoeff n k * (k : ℂ)⁻¹ :=
    integral_fejerPart_mul_laurent_inv n
  have hval := sum_fejerCoeff_mul_inv n
  have hfinal : ‖∫ φ in (0 : ℝ)..2 * π,
        S φ * laurent n (fun k ↦ (k : ℂ)⁻¹) ((Circle.exp φ)⁻¹ : Circle)‖ ≤ G * C := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun φ ↦ G * ‖S φ‖)
      (by positivity) (ae_of_all _ fun φ _ ↦ ?_)
      ((continuous_const.mul hSc.norm).intervalIntegrable _ _)).trans ?_
    · rw [norm_mul, mul_comm G]
      exact mul_le_mul_of_nonneg_left (norm_laurent_inv_le n _) (norm_nonneg _)
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hSint (by positivity)
  rw [hpair, hval, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs] at hfinal
  have h1 : (n : ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h2 : C * G < (harmonic n : ℝ) - n / (n + 1) := by linarith
  have h3 : G * C < 2 * π * |(harmonic n : ℝ) - n / (n + 1)| := by
    have h4 : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    calc G * C = C * G := mul_comm _ _
      _ < |(harmonic n : ℝ) - n / (n + 1)| := h2.trans_le (le_abs_self _)
      _ ≤ _ := le_mul_of_one_le_left (abs_nonneg _) h4
  exact absurd hfinal (not_le.2 h3)

/-- There are no minimal Marcinkiewicz-Zygmund families for `p = ∞` (p. 241). -/
theorem theorem5_sup (hm : ∀ n, Z.m n = n) : ¬ IsMZ ∞ Z := by
  rintro ⟨C, hC, hMZ⟩
  obtain ⟨n, hn⟩ := exists_lt_harmonic (C * (2 * (1 + 2 * π)))
  have hinj : Function.Injective (Z.pt n) :=
    IsMZ.injective_of_m_eq le_top ⟨C, hC, hMZ⟩ (hm n)
  have hbound : ∀ θ : ℝ, ‖(interp Z n (fun w ↦ laurent n (fun k ↦ (k : ℂ)⁻¹)
      (Circle.exp θ * w))).eval ((Circle.exp θ : ℂ)⁻¹ * 1)‖ ≤ C * (2 * (1 + 2 * π)) := fun θ ↦ by
    have h := hMZ n _ (natDegree_interp_le hinj (hm n)
      (fun w ↦ laurent n (fun k ↦ (k : ℂ)⁻¹) (Circle.exp θ * w)))
    rw [ite_eq_left rfl] at h
    have h' := h (Circle.exp θ)⁻¹
    rw [Circle.coe_inv] at h'
    rw [mul_one]
    refine h'.trans (mul_le_mul_of_nonneg_left (ciSup_le fun j ↦ ?_) hC.le)
    rw [eval_interp_pt hinj, ← Circle.coe_mul]
    exact norm_laurent_inv_le n _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    fun θ _ ↦ hbound θ
  rw [integral_eval_interp hinj (hm n)] at h
  simp only [one_zpow, mul_one] at h
  rw [sum_Icc_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Complex.norm_ratCast,
    Real.norm_of_nonneg Real.pi_pos.le, sub_zero,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π), mul_comm (C * _)] at h
  have h' := le_of_mul_le_mul_left h (by positivity)
  exact absurd ((le_abs_self _).trans h') (not_le.2 hn)

end MZ
