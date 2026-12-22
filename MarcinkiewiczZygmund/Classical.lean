/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.PlancherelPolya
public import MarcinkiewiczZygmund.Riesz

/-!
# The classical inequalities, and Example 2 (M08)

The roots of unity, `1 < p < ∞`.

## Implementation notes

* The first inequality is `exists_sum_root_le`, from the Plancherel-Pólya inequality for separated
  points; the second follows by duality from the quadrature formula at the roots of unity and
  M. Riesz's theorem.
* In Example 2 no rotation of the missing root to `1` is made (the paper rotates each generation):
  the test polynomial `∑_{k ≤ n} (ζ⁻¹ z) ^ k` is adapted to the missing root `ζ`. The points of the
  subfamily need not be known to be different.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ≥0∞}

/-- The `j`-th root of unity of order `K + 1`. -/
private def root (K : ℕ) (j : Fin (K + 1)) : Circle := Circle.exp (2 * π * j / (K + 1))

private theorem coe_root (K : ℕ) (j : Fin (K + 1)) :
    (root K j : ℂ) = Complex.exp (2 * π * Complex.I / (K + 1 : ℕ)) ^ (j : ℕ) := by
  rw [root, Circle.coe_exp, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- Two different roots of unity of order `K + 1` are at distance at least `4 / (K + 1)`. -/
private theorem le_norm_root_sub (K : ℕ) {j k : Fin (K + 1)} (h : j ≠ k) :
    4 / (K + 1 : ℝ) ≤ ‖(root K j : ℂ) - root K k‖ := by
  wlog hkj : (k : ℕ) < j generalizing j k
  · rw [norm_sub_rev]
    exact this h.symm (lt_of_le_of_ne (not_lt.1 hkj) (Fin.val_ne_of_ne h))
  have hN : (0 : ℝ) < K + 1 := by positivity
  have hd1 : (1 : ℝ) ≤ (j : ℝ) - k := by
    have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hkj
    linarith
  have hd2 : (j : ℝ) - k ≤ K := by
    have : ((j : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
  -- a representative `t ∈ [-π, π]` of the difference of the arguments
  obtain ⟨t, ht, ht', hexp⟩ : ∃ t : ℝ, |t| ≤ π ∧ 2 * π / (K + 1) ≤ |t| ∧
      Circle.exp t = Circle.exp (2 * π * ((j : ℝ) - k) / (K + 1)) := by
    rcases le_total (2 * ((j : ℝ) - k)) (K + 1) with h2 | h2
    · have h0 : 0 ≤ 2 * π * ((j : ℝ) - k) / (K + 1) :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) hN.le
      refine ⟨_, ?_, ?_, rfl⟩
      · rw [abs_of_nonneg h0, div_le_iff₀ hN]
        nlinarith [Real.pi_pos]
      · rw [abs_of_nonneg h0]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hd1) hN.le
    · refine ⟨2 * π * ((j : ℝ) - k) / (K + 1) - 2 * π, ?_, ?_, Circle.exp_sub_two_pi _⟩
      all_goals
        have e : 2 * π * ((j : ℝ) - k) / (K + 1) - 2 * π
            = -(2 * π * (K + 1 - ((j : ℝ) - k)) / (K + 1)) := by
          field_simp
          ring
        have h0 : 0 ≤ 2 * π * (K + 1 - ((j : ℝ) - k)) / (K + 1) :=
          div_nonneg (mul_nonneg (by positivity) (by linarith)) hN.le
        rw [e, abs_neg, abs_of_nonneg h0]
      · rw [div_le_iff₀ hN]
        nlinarith [Real.pi_pos]
      · exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) (by linarith)) hN.le
  have hjk : root K j = root K k * Circle.exp t := by
    rw [hexp, root, root, ← Circle.exp_add]
    congr 1
    ring
  have hnorm : ‖(root K j : ℂ) - root K k‖ = ‖(Circle.exp t : ℂ) - 1‖ := by
    rw [hjk, Circle.coe_mul, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul]
  rw [hnorm]
  refine le_trans ?_ (abs_le_norm_circleExp_sub_one ht)
  calc 4 / (K + 1 : ℝ) = 2 / π * (2 * π / (K + 1)) := by
        field_simp
        ring
    _ ≤ 2 / π * |t| := by gcongr

private theorem root_injective (K : ℕ) : Function.Injective (root K) := by
  intro j k h
  by_contra hjk
  have h1 := le_norm_root_sub K hjk
  rw [h, sub_self, norm_zero] at h1
  exact h1.not_gt (by positivity)

/-- The first inequality for the roots of unity of order `K + 1` and degrees at most `K`. -/
private theorem exists_sum_root_le {P : ℝ} (hP : 0 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (q : ℂ[X]), q.natDegree ≤ K →
      ∑ j, ‖q.eval (root K j : ℂ)‖ ^ P ≤ C * (K + 1) * circlePow P (q.eval ·) := by
  obtain ⟨C, hC, h⟩ := exists_sum_norm_eval_rpow_le hP
  refine ⟨max (2 * C) 1, by positivity, fun K q hq ↦ ?_⟩
  have h0 := circlePow_nonneg P (q.eval ·)
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hc := eq_C_of_natDegree_le_zero hq
    have h1 : circlePow P (q.eval ·) = 2 * π * ‖q.coeff 0‖ ^ P := by
      rw [hc]
      simp [circlePow]
    have h2 : ∑ j, ‖q.eval (root 0 j : ℂ)‖ ^ P = ‖q.coeff 0‖ ^ P := by
      rw [hc]
      simp
    rw [h2, Nat.cast_zero, zero_add, mul_one]
    calc ‖q.coeff 0‖ ^ P ≤ 2 * π * ‖q.coeff 0‖ ^ P :=
          le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
      _ = 1 * circlePow P (q.eval ·) := by rw [h1, one_mul]
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have harc (x : ℝ) : (arcCard (root K) x (1 / K) : ℝ) ≤ 2 := by
      refine (arcCard_le_of_separated (δ := 4 / (K + 1)) (by positivity)
        (fun j k hjk ↦ le_norm_root_sub K hjk) (by positivity) x).trans ?_
      have : (1 / K : ℝ) / (4 / (K + 1)) ≤ 1 := by
        rw [div_le_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    refine (h K hK (root K) 2 harc q hq).trans ?_
    gcongr ?_ * circlePow P _
    calc C * 2 * K = 2 * C * K := by ring
      _ ≤ max (2 * C) 1 * (K + 1) := by
          gcongr
          · exact le_max_left _ _
          · linarith

/-- The orthogonality of the characters of the group of the roots of unity. -/
private theorem sum_root_pow_mul_conj {K a b : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    ∑ j, (root K j : ℂ) ^ a * (starRingEnd ℂ) ((root K j : ℂ) ^ b)
      = if a = b then (K + 1 : ℂ) else 0 := by
  set ζ := Complex.exp (2 * π * Complex.I / (K + 1 : ℕ)) with hζdef
  have hζ : IsPrimitiveRoot ζ (K + 1) := Complex.isPrimitiveRoot_exp _ K.succ_ne_zero
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  set w := ζ ^ ((a : ℤ) - b) with hw
  have hterm (j : Fin (K + 1)) :
      (root K j : ℂ) ^ a * (starRingEnd ℂ) ((root K j : ℂ) ^ b) = w ^ (j : ℕ) := by
    rw [map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, coe_root, ← hζdef, hw,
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

private theorem integral_circleExp_pow_mul_conj (a b : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π,
        (Circle.exp θ : ℂ) ^ a * (starRingEnd ℂ) ((Circle.exp θ : ℂ) ^ b)
      = if a = b then 2 * (π : ℂ) else 0 := by
  have h (θ : ℝ) : (Circle.exp θ : ℂ) ^ a * (starRingEnd ℂ) ((Circle.exp θ : ℂ) ^ b)
      = (Circle.exp θ : ℂ) ^ ((a : ℤ) - b) := by
    rw [map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_sub₀ (Circle.coe_ne_zero _),
      zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  simp_rw [h]
  rw [integral_circleExp_zpow]
  simp only [sub_eq_zero, Nat.cast_inj]
  split_ifs <;> simp

/-- Quadrature: the integral of `q * conj r` is a sum over the roots of unity. -/
private theorem integral_eval_mul_conj_eval {K : ℕ} {q r : ℂ[X]} (hq : q.natDegree ≤ K)
    (hr : r.natDegree ≤ K) :
    ∫ θ in (0 : ℝ)..2 * π,
        q.eval (Circle.exp θ : ℂ) * (starRingEnd ℂ) (r.eval (Circle.exp θ : ℂ))
      = 2 * π / (K + 1) *
        ∑ j, q.eval (root K j : ℂ) * (starRingEnd ℂ) (r.eval (root K j : ℂ)) := by
  have hexpand (z : ℂ) : q.eval z * (starRingEnd ℂ) (r.eval z)
      = ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1),
          q.coeff a * (starRingEnd ℂ) (r.coeff b) * (z ^ a * (starRingEnd ℂ) (z ^ b)) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), eval_eq_sum_range' (Nat.lt_succ_of_le hr),
      map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul]
    ring
  have hcont (a b : ℕ) : Continuous fun θ : ℝ ↦ q.coeff a * (starRingEnd ℂ) (r.coeff b) *
      ((Circle.exp θ : ℂ) ^ a * (starRingEnd ℂ) ((Circle.exp θ : ℂ) ^ b)) := by
    fun_prop
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum fun a _ ↦
    (continuous_finsetSum _ fun b _ ↦ hcont a b).intervalIntegrable _ _]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun b _ ↦ (hcont a b).intervalIntegrable _ _]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_circleExp_pow_mul_conj, ← Finset.mul_sum,
    sum_root_pow_mul_conj (Finset.mem_range_succ_iff.1 ha) (Finset.mem_range_succ_iff.1 hb)]
  have hK : (K + 1 : ℂ) ≠ 0 := by exact_mod_cast K.succ_ne_zero
  split_ifs
  · field_simp
  · simp

private theorem coeff_partialSum {n a : ℕ} (g : ℂ → ℂ) (ha : a ≤ n) :
    (partialSum n g).coeff a = circleCoeff g a := by
  rw [partialSum, finsetSum_coeff]
  simp [coeff_monomial, Finsupp.single_apply, Nat.lt_succ_of_le ha]

private theorem natDegree_partialSum_le (n : ℕ) (g : ℂ → ℂ) : (partialSum n g).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk ↦
    (natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.1 hk)

/-- A polynomial of degree at most `n` does not see the difference between `g` and its partial
sum. -/
private theorem integral_eval_mul_conj_partialSum {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n)
    {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1)) :
    ∫ θ in (0 : ℝ)..2 * π, q.eval (Circle.exp θ : ℂ) * (starRingEnd ℂ) (g (Circle.exp θ))
      = ∫ θ in (0 : ℝ)..2 * π, q.eval (Circle.exp θ : ℂ) *
          (starRingEnd ℂ) ((partialSum n g).eval (Circle.exp θ : ℂ)) := by
  have hgc : Continuous fun θ : ℝ ↦ g (Circle.exp θ) :=
    hg.comp_continuous (by fun_prop) fun θ ↦ by simp
  have key {h : ℝ → ℂ} (hh : Continuous h) :
      ∫ θ in (0 : ℝ)..2 * π, q.eval (Circle.exp θ : ℂ) * (starRingEnd ℂ) (h θ)
        = ∑ a ∈ Finset.range (n + 1), q.coeff a *
            ∫ θ in (0 : ℝ)..2 * π, (Circle.exp θ : ℂ) ^ a * (starRingEnd ℂ) (h θ) := by
    simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun a _ ↦ intervalIntegral.integral_const_mul _ _
    · exact fun a _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  rw [key hgc, key (h := fun θ : ℝ ↦ (partialSum n g).eval (Circle.exp θ : ℂ)) (by fun_prop)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' := Finset.mem_range_succ_iff.1 ha
  congr 1
  have hcoeff : ∫ θ in (0 : ℝ)..2 * π, (Circle.exp θ : ℂ) ^ a * (starRingEnd ℂ) (g (Circle.exp θ))
      = 2 * π * (starRingEnd ℂ) (circleCoeff g a) := by
    have h2π : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hconj : (starRingEnd ℂ) (2 * π : ℂ)⁻¹ = (2 * π : ℂ)⁻¹ := by
      simp [map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat]
    rw [circleCoeff, map_mul, hconj, mul_inv_cancel_left₀ h2π,
      ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_I,
      map_natCast, Int.cast_natCast]
    rw [mul_comm, Circle.coe_exp, ← Complex.exp_natCast_mul]
    congr 2
    ring_nf
  have hr : (partialSum n g).natDegree ≤ n := natDegree_partialSum_le n g
  rw [hcoeff]
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hr), map_sum, map_mul, Finset.mul_sum,
    mul_left_comm]
  rw [intervalIntegral.integral_finsetSum fun b _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_circleExp_pow_mul_conj]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, ite_eq_left ha, coeff_partialSum g ha']
  ring

/-- The map `x ↦ |x| ^ (P - 2) x` is continuous for `P > 1`. -/
private theorem continuous_norm_rpow_mul {P : ℝ} (hP : 1 < P) :
    Continuous fun x : ℂ ↦ ((‖x‖ ^ (P - 2) : ℝ) : ℂ) * x := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have hb : ∀ y : ℂ, ‖((‖y‖ ^ (P - 2) : ℝ) : ℂ) * y‖ ≤ ‖y‖ ^ (P - 1) := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [Real.rpow_nonneg]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_add_one (norm_ne_zero_iff.2 hy)]
      exact le_of_eq (by ring_nf)
    have ht : Tendsto (fun y : ℂ ↦ ‖y‖ ^ (P - 1)) (𝓝 0) (𝓝 0) := by
      have := (continuous_norm (E := ℂ)).rpow_const (p := P - 1) fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : P - 1 ≠ 0)] using this.tendsto 0
    simpa [ContinuousAt] using squeeze_zero_norm hb ht
  · exact (Complex.continuous_ofReal.continuousAt.comp
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hx)))).mul
      continuousAt_id

/-- The second inequality for the roots of unity of order `K + 1` and degrees at most `K`,
by duality. -/
private theorem exists_circlePow_le_sum_root {P : ℝ} (hP : 1 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (q : ℂ[X]), q.natDegree ≤ K →
      circlePow P (q.eval ·) ≤ C * ((∑ j, ‖q.eval (root K j : ℂ)‖ ^ P) / (K + 1)) := by
  set Q := P.conjExponent
  have hPQ : P.HolderConjugate Q := Real.HolderConjugate.conjExponent hP
  have hQ : 1 < Q := hPQ.symm.lt
  obtain ⟨CA, hCA, hA⟩ := exists_sum_root_le (P := Q) (by linarith)
  obtain ⟨CR, hCR, hR⟩ := exists_circlePow_partialSum_le hQ
  set B := CA * CR with hB
  have hB0 : 0 < B := mul_pos hCA hCR
  refine ⟨(2 * π * B ^ (1 / Q)) ^ P, by positivity, fun K q hq ↦ ?_⟩
  set I := circlePow P (q.eval ·) with hI
  set S := ∑ j, ‖q.eval (root K j : ℂ)‖ ^ P
  have hN : (0 : ℝ) < K + 1 := by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  rcases (circlePow_nonneg P (q.eval ·)).eq_or_lt with h0 | hI0
  · rw [hI, ← h0]
    positivity
  rw [← hI] at hI0
  set g : ℂ → ℂ := fun z ↦ ((‖q.eval z‖ ^ (P - 2) : ℝ) : ℂ) * q.eval z with hg
  have hgc : Continuous g := (continuous_norm_rpow_mul hP).comp q.continuous
  set r := partialSum K g
  -- `∫ |q| ^ P = ∫ q * conj g`
  have h1 : (I : ℂ) = ∫ θ in (0 : ℝ)..2 * π,
      q.eval (Circle.exp θ : ℂ) * (starRingEnd ℂ) (g (Circle.exp θ)) := by
    rw [hI, circlePow, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set x := q.eval (Circle.exp θ : ℂ) with hx
    have : ‖x‖ ^ P = ‖x‖ ^ (P - 2) * ‖x‖ ^ 2 := by
      rcases eq_or_ne x 0 with h | h
      · simp [h, Real.zero_rpow (by linarith : P ≠ 0)]
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add (norm_pos_iff.2 h)]
      norm_num
    simp only [hg, ← hx, map_mul, Complex.conj_ofReal]
    rw [mul_left_comm, Complex.mul_conj', this]
    push_cast
    ring
  -- the quadrature formula
  have h2 : (I : ℂ) = 2 * π / (K + 1) *
      ∑ j, q.eval (root K j : ℂ) * (starRingEnd ℂ) (r.eval (root K j : ℂ)) := by
    rw [h1, integral_eval_mul_conj_partialSum hq hgc.continuousOn,
      integral_eval_mul_conj_eval hq (natDegree_partialSum_le K g)]
  have h3 : ‖∑ j, q.eval (root K j : ℂ) * (starRingEnd ℂ) (r.eval (root K j : ℂ))‖
      ≤ S ^ (1 / P) * (∑ j, ‖r.eval (root K j : ℂ)‖ ^ Q) ^ (1 / Q) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul, RCLike.norm_conj]
    have := Real.inner_le_Lp_mul_Lq Finset.univ (fun j ↦ ‖q.eval (root K j : ℂ)‖)
      (fun j ↦ ‖r.eval (root K j : ℂ)‖) hPQ
    simpa only [abs_norm] using this
  have h4 : circlePow Q g = I := by
    rw [hI, circlePow, circlePow]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set x := q.eval (Circle.exp θ : ℂ) with hx
    have : ‖g (Circle.exp θ)‖ = ‖x‖ ^ (P - 1) := by
      simp only [hg, ← hx]
      rcases eq_or_ne x 0 with h | h
      · simp [h, Real.zero_rpow (by linarith : P - 1 ≠ 0)]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_add_one (norm_ne_zero_iff.2 h)]
      ring_nf
    simp only [this]
    rw [← Real.rpow_mul (norm_nonneg _), hPQ.sub_one_mul_conj]
  have h5 : ∑ j, ‖r.eval (root K j : ℂ)‖ ^ Q ≤ B * (K + 1) * I := by
    refine (hA K r (natDegree_partialSum_le K g)).trans ?_
    have := hR K g hgc.continuousOn
    rw [h4] at this
    calc CA * (K + 1) * circlePow Q (r.eval ·) ≤ CA * (K + 1) * (CR * I) := by gcongr
      _ = B * (K + 1) * I := by rw [hB]; ring
  have h6 : I ≤ 2 * π * B ^ (1 / Q) * (S / (K + 1)) ^ (1 / P) * I ^ (1 / Q) := by
    have hsum : 1 / P + 1 / Q = 1 := by
      simpa only [one_div] using hPQ.inv_add_inv_eq_one
    have hNpow : (K + 1 : ℝ) ^ (1 / Q) / (K + 1) = ((K + 1 : ℝ) ^ (1 / P))⁻¹ := by
      rw [show (1 / Q : ℝ) = 1 - 1 / P by linarith, Real.rpow_sub hN, Real.rpow_one]
      field_simp
    have hnorm : I = 2 * π / (K + 1) *
        ‖∑ j, q.eval (root K j : ℂ) * (starRingEnd ℂ) (r.eval (root K j : ℂ))‖ := by
      have := congrArg norm h2
      rw [Complex.norm_real, Real.norm_of_nonneg hI0.le, norm_mul] at this
      have hc : (2 * π / (K + 1) : ℂ) = ((2 * π / (K + 1) : ℝ) : ℂ) := by push_cast; ring
      rwa [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    calc I ≤ 2 * π / (K + 1) * (S ^ (1 / P) * (B * (K + 1) * I) ^ (1 / Q)) := by
          refine hnorm.le.trans ?_
          gcongr
          refine h3.trans ?_
          gcongr
      _ = 2 * π * B ^ (1 / Q) * S ^ (1 / P) * ((K + 1 : ℝ) ^ (1 / Q) / (K + 1))
            * I ^ (1 / Q) := by
          rw [Real.mul_rpow (by positivity) hI0.le, Real.mul_rpow hB0.le hN.le]
          ring
      _ = _ := by
          rw [hNpow, Real.div_rpow hS0 hN.le]
          ring
  have h7 : I ^ (1 / P) ≤ 2 * π * B ^ (1 / Q) * (S / (K + 1)) ^ (1 / P) := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hI0 (1 / Q))
    rw [← Real.rpow_add hI0]
    have hsum : 1 / P + 1 / Q = 1 := by
      simpa only [one_div] using hPQ.inv_add_inv_eq_one
    rwa [hsum, Real.rpow_one]
  have h8 := Real.rpow_le_rpow (by positivity) h7 (by linarith : (0 : ℝ) ≤ P)
  have hPP : 1 / P * P = 1 := by field_simp
  rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hI0.le,
    ← Real.rpow_mul (by positivity), hPP, Real.rpow_one, Real.rpow_one] at h8

/-- **The classical Marcinkiewicz-Zygmund inequalities** (1), `1 < p < ∞`: the roots of unity of
order `M n + 1`, with `M n ≥ n`, are a Marcinkiewicz-Zygmund family. The inequality (1) is the case
`M n = n`. -/
theorem isMZ_rootsFamily_of_le (hp : 1 < p) (hp' : p ≠ ∞) {M : ℕ → ℕ} (hM : ∀ n, n ≤ M n) :
    IsMZ p (rootsFamily M) := by
  have hP : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
  obtain ⟨C₁, hC₁, h₁⟩ := exists_sum_root_le (P := p.toReal) (by linarith)
  obtain ⟨C₂, -, h₂⟩ := exists_circlePow_le_sum_root hP
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun n q hq ↦ ?_⟩
  rw [ite_eq_right hp']
  have hq' : q.natDegree ≤ M n := hq.trans (hM n)
  have hD : discretePow (rootsFamily M) p.toReal n (q.eval ·)
      = (∑ j, ‖q.eval (root (M n) j : ℂ)‖ ^ p.toReal) / (M n + 1) := rfl
  rw [hD]
  constructor
  · rw [inv_mul_le_iff₀ (lt_max_of_lt_left hC₁), div_le_iff₀ (by positivity)]
    refine (h₁ (M n) q hq').trans ?_
    rw [mul_right_comm]
    gcongr
    · exact circlePow_nonneg _ _
    · exact le_max_left _ _
  · refine (h₂ (M n) q hq').trans ?_
    gcongr
    exact le_max_right _ _

/-- **Example 2.** The roots of unity of order `n + 2` are a Marcinkiewicz-Zygmund family for `L^p`,
`1 < p < ∞`, that contains no minimal one. -/
theorem example2 (hp : 1 < p) (hp' : p ≠ ∞) :
    IsMZ p (rootsFamily fun n ↦ n + 1) ∧
      ¬ ∃ W : TriangularFamily, W.IsSubfamily (rootsFamily fun n ↦ n + 1) ∧ (∀ n, W.m n = n) ∧
        IsMZ p W := by
  refine ⟨isMZ_rootsFamily_of_le hp hp' fun n ↦ n.le_succ, ?_⟩
  rintro ⟨W, hsub, hm, hW⟩
  have hP : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
  set P := p.toReal with hPdef
  obtain ⟨C, -, hMZ⟩ := hW
  obtain ⟨C₁, hC₁, hNik⟩ := exists_norm_eval_rpow_le (p := P) (by linarith)
  have key (n : ℕ) : (n + 1 : ℝ) ^ (P - 1) ≤ C₁ * C := by
    -- one of the `n + 2` roots is missing
    obtain ⟨k, hk⟩ : ∃ k, root (n + 1) k ∉ range (W.pt n) := by
      by_contra! h
      have := Fintype.card_le_of_injective (fun k ↦ (h k).choose) fun a b hab ↦
        root_injective (n + 1) <| by
          rw [← (h a).choose_spec, ← (h b).choose_spec]
          exact congrArg _ hab
      simp only [Fintype.card_fin, hm n] at this
      omega
    set ζ : ℂ := (root (n + 1) k : ℂ) with hζ
    have hζ0 : ζ ≠ 0 := Circle.coe_ne_zero _
    have hpow (j : Fin (n + 1 + 1)) : (root (n + 1) j : ℂ) ^ (n + 2) = 1 := by
      have h := (Complex.isPrimitiveRoot_exp (n + 1 + 1) (by omega)).pow_eq_one
      rw [coe_root, ← pow_mul, mul_comm (j : ℕ), pow_mul]
      exact (congrArg (· ^ (j : ℕ)) h).trans (one_pow _)
    set q : ℂ[X] := ∑ a ∈ Finset.range (n + 1), (Polynomial.C ζ⁻¹ * X) ^ a with hqdef
    have heval (z : ℂ) : q.eval z = ∑ a ∈ Finset.range (n + 1), (ζ⁻¹ * z) ^ a := by
      simp [hqdef, eval_finsetSum]
    have hdeg : q.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun a ha ↦ by
      refine (natDegree_pow_le_of_le a ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans ?_
      rw [mul_one]
      exact Finset.mem_range_succ_iff.1 ha
    have hone (i : Fin (W.m n + 1)) : ‖q.eval (W.pt n i : ℂ)‖ = 1 := by
      obtain ⟨j, hj⟩ := hsub n (mem_range_self i)
      change root (n + 1) j = W.pt n i at hj
      set η := ζ⁻¹ * (W.pt n i : ℂ) with hη
      have hη1 : η ≠ 1 := fun h ↦ hk ⟨i, Circle.coe_injective
        ((inv_mul_eq_one₀ hζ0).1 h).symm⟩
      have hηN : η ^ (n + 2) = 1 := by
        rw [hη, mul_pow, inv_pow, hζ, ← hj, hpow k, hpow j, inv_one, one_mul]
      have hsum : q.eval (W.pt n i : ℂ) = -η ^ (n + 1) := by
        rw [heval, ← hη, eq_neg_iff_add_eq_zero, ← Finset.sum_range_succ, geom_sum_eq hη1,
          hηN, sub_self, zero_div]
      have hηn : ‖η‖ = 1 := by
        rw [hη, norm_mul, norm_inv, hζ, Circle.norm_coe, Circle.norm_coe, inv_one, one_mul]
      rw [hsum, norm_neg, norm_pow, hηn, one_pow]
    have hdisc : discretePow W P n (q.eval ·) = 1 := by
      rw [discretePow]
      simp only [hone, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)
    have hcirc : circlePow P (q.eval ·) ≤ C := by
      have := hMZ n q hdeg
      rw [ite_eq_right hp', ← hPdef, hdisc] at this
      simpa only [mul_one] using this.2
    have hval : ‖q.eval ζ‖ = n + 1 := by
      rw [heval, inv_mul_cancel₀ hζ0]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast Complex.norm_natCast (n + 1)
    have h := hNik n q hdeg (root (n + 1) k)
    rw [← hζ, hval] at h
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [Real.rpow_sub_one hn.ne', div_le_iff₀ hn]
    calc (n + 1 : ℝ) ^ P ≤ C₁ * (n + 1) * circlePow P (q.eval ·) := h
      _ ≤ C₁ * (n + 1) * C := by gcongr
      _ = C₁ * C * (n + 1) := by ring
  have htend : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (P - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (C₁ * C)).exists
  exact (key n).not_gt hn

end MZ
