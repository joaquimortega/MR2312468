/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Hardy

/-!
# The Plancherel-Pólya inequality (M04)

Theorem 9, first for one finite family of points, with explicit dependence on the number of points
in the arcs of length `1 / n`.

## Implementation notes

* NOTEBOOK: for the converse the paper tests with `(z^m - 1) / (m (z - 1))` and claims
  `‖q_m‖_p^p ≃ 1 / m`, which is false for `p = 1` (the norm is of order `(log m) / m`).  We use the
  polynomial of `exists_localizer`, rotated to the centre of the arc.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ} {Z : TriangularFamily}

private theorem continuous_norm_eval_rpow (hp : 0 ≤ p) (q : ℂ[X]) :
    Continuous fun z : ℂ ↦ ‖q.eval z‖ ^ p :=
  Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp

/-- The submean property of `|q|^p` on the disc of radius `1 / n`. -/
private theorem norm_eval_rpow_le_integral_ball (hp : 0 ≤ p) {n : ℕ} (hn : 1 ≤ n) (q : ℂ[X])
    (w : ℂ) :
    ‖q.eval w‖ ^ p ≤ (n : ℝ) ^ 2 / π * ∫ z in ball w (1 / n), ‖q.eval z‖ ^ p := by
  have : (0 : ℝ) < n := by positivity
  have hr : (0 : ℝ) < 1 / n := by positivity
  have han : AnalyticOnNhd ℂ (fun z ↦ q.eval z) (closedBall w (1 / n)) :=
    (q.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have h := han.norm_rpow_le_setAverage_ball hr hp
  have hvol : volume.real (ball w (1 / n)) = π / (n : ℝ) ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  rwa [setAverage_eq, smul_eq_mul, hvol, inv_div] at h

/-- The points within distance `1 / n` of a given point are at most `9 A`. -/
private theorem card_filter_le {n : ℕ} (hn : 1 ≤ n) {ι : Type} [Fintype ι] (z : ι → Circle)
    {A : ℝ} (hA : ∀ x, (arcCard z x (1 / n) : ℝ) ≤ A) (ζ : ℂ)
    [DecidablePred fun j ↦ ζ ∈ ball (z j : ℂ) (1 / n)] :
    ((Finset.univ.filter fun j ↦ ζ ∈ ball (z j : ℂ) (1 / n)).card : ℝ) ≤ 9 * A := by
  have hn0 : (0 : ℝ) < n := by positivity
  set S := Finset.univ.filter fun j ↦ ζ ∈ ball (z j : ℂ) (1 / n) with hS
  have hA0 : 0 ≤ A := (Nat.cast_nonneg _).trans (hA 0)
  rcases S.eq_empty_or_nonempty with h | ⟨j₀, hj₀⟩
  · rw [h, Finset.card_empty, Nat.cast_zero]
    positivity
  set x₀ := Complex.arg (z j₀ : ℂ)
  have hz₀ : Circle.exp x₀ = z j₀ := Circle.exp_arg _
  have hsub : ∀ j ∈ S, ∃ t ∈ Ioo (x₀ - 4 / n) (x₀ - 4 / n + 8 / n), Circle.exp t = z j := by
    intro j hj
    have h1 : dist ζ (z j : ℂ) < 1 / n := by
      simpa [hS] using hj
    have h2 : dist ζ (z j₀ : ℂ) < 1 / n := by
      simpa [hS] using hj₀
    have h3 : ‖(z j : ℂ) - z j₀‖ < 2 / n := by
      rw [← dist_eq_norm, show (2 : ℝ) / n = 1 / n + 1 / n by ring]
      exact (dist_triangle_left _ _ ζ).trans_lt (add_lt_add h1 h2)
    obtain ⟨t, ht, hzt⟩ := exists_eq_mul_circleExp (z j) (z j₀)
    have h4 : ‖(z j : ℂ) - z j₀‖ = ‖(Circle.exp t : ℂ) - 1‖ := by
      rw [hzt, Circle.coe_mul, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul]
    have h5 := (abs_le_norm_circleExp_sub_one ht).trans_lt (h4 ▸ h3)
    have h6 : |t| < π / n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos] at h5
      have h7 : (2 : ℝ) / n * π = 2 * (π / n) := by ring
      linarith
    have h8 : π / n ≤ 4 / n := div_le_div_of_nonneg_right Real.pi_le_four hn0.le
    obtain ⟨h9, h10⟩ := abs_lt.1 (h6.trans_le h8)
    have h11 : x₀ - 4 / n + 8 / n = x₀ + 4 / n := by ring
    refine ⟨x₀ + t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Circle.exp_add, hz₀, ← hzt]
  have hcard : S.card ≤ arcCard z (x₀ - 4 / n) (8 / n) := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_le_card_of_injective (fun j ↦ ⟨j.val, hsub j.val j.property⟩)
      fun a b h ↦ Subtype.ext (by simpa using h)
  refine (Nat.cast_le.2 hcard).trans ?_
  have h := arcCard_le_mul (z := z) (L := 8 / n) (L' := 1 / n) (A := A) (N := 9)
    (by rw [Nat.cast_ofNat, mul_one_div]; gcongr; norm_num) hA (x₀ - 4 / n)
  simpa using h

/-- If every arc of length `1 / n` contains at most `A` of the points `z_j`, then
`∑ |q(z_j)|^p ≤ C A n ‖q‖_p^p` for the polynomials of degree at most `n`. -/
theorem exists_sum_norm_eval_rpow_le (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {ι : Type} [Fintype ι] (z : ι → Circle) (A : ℝ),
      (∀ x, (arcCard z x (1 / n) : ℝ) ≤ A) → ∀ q : ℂ[X], q.natDegree ≤ n →
        ∑ j, ‖q.eval (z j : ℂ)‖ ^ p ≤ C * A * n * circlePow p (q.eval ·) := by
  classical
  obtain ⟨C₈, hC₈, h8⟩ := corollary8 (p := p) hp
  refine ⟨9 * C₈ / π, by positivity, fun n hn ι _ z A hA q hq ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by positivity
  have : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast hn
  have hA0 : 0 ≤ A := (Nat.cast_nonneg _).trans (hA 0)
  set g : ℂ → ℝ := fun ζ ↦ ‖q.eval ζ‖ ^ p
  have hgc : Continuous g := continuous_norm_eval_rpow hp.le q
  have hg0 : ∀ ζ, 0 ≤ g ζ := fun ζ ↦ Real.rpow_nonneg (norm_nonneg _) _
  set a := 1 - 1 / (n : ℝ)
  set b := 1 + 1 / (n : ℝ)
  set K := {ζ : ℂ | a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ b}
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset ?_ fun ζ hζ ↦ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · simpa using hζ.2
  have hgK : IntegrableOn g K := hgc.continuousOn.integrableOn_compact hKc
  have hsub : ∀ j, ball (z j : ℂ) (1 / n) ⊆ K := by
    intro j ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ
    have h1 := abs_norm_sub_norm_le ζ (z j : ℂ)
    rw [Circle.norm_coe] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 (h1.trans hζ.le)
    exact ⟨by linarith, by linarith⟩
  have hae : ({ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b} : Set ℂ) =ᵐ[volume] K := by
    have hs : ∀ r : ℝ, ∀ᵐ ζ : ℂ, ‖ζ‖ ≠ r := by
      intro r
      have h : volume (sphere (0 : ℂ) r) = 0 := Measure.addHaar_sphere _ _ _
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ζ hζ
      simpa using hζ
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hs a, hs b] with ζ h1 h2
    exact ⟨fun h ↦ ⟨h.1.le, h.2.le⟩,
      fun h ↦ ⟨lt_of_le_of_ne h.1 h1.symm, lt_of_le_of_ne h.2 h2⟩⟩
  have hint : ∀ j, IntegrableOn ((ball (z j : ℂ) (1 / n)).indicator g) K :=
    fun j ↦ hgK.indicator measurableSet_ball
  have hsum : ∑ j, ∫ ζ in ball (z j : ℂ) (1 / n), g ζ ≤ 9 * A * ∫ ζ in K, g ζ := by
    have h1 : ∀ j, ∫ ζ in ball (z j : ℂ) (1 / n), g ζ =
        ∫ ζ in K, (ball (z j : ℂ) (1 / n)).indicator g ζ := by
      intro j
      rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right (hsub j)]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, ← integral_finsetSum _ fun j _ ↦ hint j,
      ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun j _ ↦ hint j) (hgK.const_mul _)
      fun ζ ↦ ?_
    simp only [indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_filter_le hn z hA ζ) (hg0 ζ)
  have hC := (h8 n q hn hq).2
  rw [setIntegral_congr_set hae, ← le_div_iff₀' hn0] at hC
  calc ∑ j, ‖q.eval (z j : ℂ)‖ ^ p
      ≤ ∑ j, (n : ℝ) ^ 2 / π * ∫ ζ in ball (z j : ℂ) (1 / n), g ζ :=
        Finset.sum_le_sum fun j _ ↦ norm_eval_rpow_le_integral_ball hp.le hn q _
    _ = (n : ℝ) ^ 2 / π * ∑ j, ∫ ζ in ball (z j : ℂ) (1 / n), g ζ := by rw [Finset.mul_sum]
    _ ≤ (n : ℝ) ^ 2 / π * (9 * A * (C₈ * circlePow p (q.eval ·) / n)) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hC (by positivity)
    _ = 9 * C₈ / π * A * n * circlePow p (q.eval ·) := by
        field_simp

private theorem circlePow_const (p : ℝ) (c : ℂ) :
    circlePow p (fun _ ↦ c) = 2 * π * ‖c‖ ^ p := by
  simp [circlePow]

/-- A polynomial of degree `0`: the value at any point is controlled by the norm. -/
private theorem norm_eval_rpow_of_natDegree_eq_zero {q : ℂ[X]} (hq : q.natDegree ≤ 0) (w : ℂ) :
    ‖q.eval w‖ ^ p = (2 * π)⁻¹ * circlePow p (q.eval ·) := by
  rw [eq_C_of_natDegree_le_zero hq]
  simp only [eval_C]
  rw [circlePow_const, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- Nikolskii's inequality: `|q(w)|^p ≤ C (n + 1) ‖q‖_p^p` on the circle. -/
theorem exists_norm_eval_rpow_le (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n → ∀ w : Circle,
      ‖q.eval (w : ℂ)‖ ^ p ≤ C * (n + 1) * circlePow p (q.eval ·) := by
  obtain ⟨C, hC, h⟩ := exists_sum_norm_eval_rpow_le (p := p) hp
  refine ⟨max C (2 * π)⁻¹, lt_max_of_lt_left hC, fun n q hq w ↦ ?_⟩
  have hI : 0 ≤ circlePow p (q.eval ·) := circlePow_nonneg _ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_eval_rpow_of_natDegree_eq_zero hq, Nat.cast_zero, zero_add, mul_one]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hI
  · have h1 := h n hn (ι := Unit) (fun _ ↦ w) 1 (fun x ↦ by
      have : arcCard (fun _ : Unit ↦ w) x (1 / n) ≤ 1 :=
        (Finite.card_subtype_le _).trans_eq (by simp)
      exact_mod_cast this) q hq
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul,
      mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hI)
    exact mul_le_mul (le_max_left _ _) (by linarith) (Nat.cast_nonneg _)
      (le_max_of_le_left hC.le)

/-- Conversely, if `∑ |q(z_j)|^p ≤ B ‖q‖_p^p` for the polynomials of degree at most `n`, then every
arc of length `1 / n` contains at most `C B / n` points. -/
theorem exists_arcCard_le (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {ι : Type} [Fintype ι] (z : ι → Circle) (B : ℝ),
      (∀ q : ℂ[X], q.natDegree ≤ n →
        ∑ j, ‖q.eval (z j : ℂ)‖ ^ p ≤ B * circlePow p (q.eval ·)) →
      ∀ x, (arcCard z x (1 / n) : ℝ) ≤ C * B / n := by
  classical
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine ⟨4 ^ p * (4 * π), by positivity, fun n hn ι _ z B hB x ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨a, hadeg, -, -, halow, haint⟩ := exists_localizer n
  have hB0 : 0 ≤ B := by
    have h := hB 1 (by simp)
    simp only [eval_one, norm_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h
    rw [circlePow_const, norm_one, Real.one_rpow, mul_one] at h
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h) Real.two_pi_pos
  set w := Circle.exp (x + 1 / (2 * n))
  set q : ℂ[X] := a.comp (C ((w⁻¹ : Circle) : ℂ) * X) with hqdef
  have hqeval : ∀ y : ℂ, q.eval y = a.eval (((w⁻¹ : Circle) : ℂ) * y) := by
    simp [hqdef]
  have hqdeg : q.natDegree ≤ n := by
    refine natDegree_comp_le.trans ((Nat.mul_le_mul hadeg ?_).trans (mul_one n).le)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hqI : circlePow p (q.eval ·) = circlePow p (a.eval ·) := by
    simp only [hqeval]
    exact circlePow_mul_left p (a.eval ·) w⁻¹
  set S := Finset.univ.filter fun j ↦ ∃ t ∈ Ioo x (x + 1 / n), Circle.exp t = z j
  have hScard : arcCard z x (1 / n) = S.card := by
    rw [arcCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hlow : ∀ j ∈ S, (1 / 4 : ℝ) ^ p ≤ ‖q.eval (z j : ℂ)‖ ^ p := by
    intro j hj
    obtain ⟨t, ht, htz⟩ := (Finset.mem_filter.1 hj).2
    refine Real.rpow_le_rpow (by norm_num) ?_ hp0
    have h1 : ((w⁻¹ : Circle) : ℂ) * z j = Circle.exp (t - (x + 1 / (2 * n))) := by
      rw [← htz, ← Circle.coe_mul, Circle.exp_sub, div_eq_inv_mul]
    rw [hqeval, h1]
    refine halow _ ?_
    have h2 : |t - (x + 1 / (2 * n))| ≤ 1 / (2 * n) := by
      have h3 : (1 : ℝ) / n = 1 / (2 * n) + 1 / (2 * n) := by
        field_simp
        ring
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    refine (mul_le_mul_of_nonneg_right h2 hn0.le).trans ?_
    have h4 : 1 / (2 * (n : ℝ)) * n = 1 / 2 := by field_simp
    rw [h4]
    norm_num
  have h1 : (S.card : ℝ) * (1 / 4) ^ p ≤ B * (4 * π / (n + 1)) := by
    calc (S.card : ℝ) * (1 / 4) ^ p = ∑ _j ∈ S, (1 / 4 : ℝ) ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, ‖q.eval (z j : ℂ)‖ ^ p := Finset.sum_le_sum hlow
      _ ≤ ∑ j, ‖q.eval (z j : ℂ)‖ ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      _ ≤ B * circlePow p (q.eval ·) := hB q hqdeg
      _ ≤ B * (4 * π / (n + 1)) := by
          rw [hqI]
          exact mul_le_mul_of_nonneg_left (haint p hp) hB0
  have h2 : B * (4 * π / (n + 1)) ≤ B * (4 * π / n) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hn0 (by linarith)) hB0
  have h3 := h1.trans h2
  rw [one_div, Real.inv_rpow (by norm_num), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at h3
  rw [hScard]
  exact h3.trans_eq (by ring)

/-- **Theorem 9** (Plancherel-Pólya). Condition (6) characterizes the families that satisfy the
first Marcinkiewicz-Zygmund inequality (7), for each `1 ≤ p < ∞`. -/
theorem theorem9 (hp : 1 ≤ p) : Z.HasBoundedCount ↔ IsPlancherelPolya p Z := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm : ∀ n : ℕ, (0 : ℝ) < Z.m n + 1 := fun n ↦ by positivity
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨C₁, hC₁, h1⟩ := exists_sum_norm_eval_rpow_le (p := p) hp0
    have : 0 ≤ C := le_trans (by positivity) (hC 1 le_rfl 0)
    refine ⟨max (C₁ * C) (2 * π)⁻¹, fun n q hq ↦ ?_⟩
    have hI : 0 ≤ circlePow p (q.eval ·) := circlePow_nonneg _ _
    rw [discretePow, div_le_iff₀ (hm n)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [norm_eval_rpow_of_natDegree_eq_zero hq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hI) (hm 0).le
    · have hn0 : (0 : ℝ) < n := by positivity
      have hA : ∀ x, (arcCard (Z.pt n) x (1 / n) : ℝ) ≤ C * (Z.m n + 1) / n := by
        intro x
        have h := hC n hn x
        rw [arcCount_eq_arcCard, ← mul_div_assoc, div_le_iff₀ (hm n)] at h
        rwa [le_div_iff₀ hn0]
      refine (h1 n hn (Z.pt n) _ hA q hq).trans ?_
      have h2 : C₁ * (C * (Z.m n + 1) / n) * n * circlePow p (q.eval ·) =
          C₁ * C * circlePow p (q.eval ·) * (Z.m n + 1) := by field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hI) (hm n).le
  · rintro ⟨C, hC⟩
    obtain ⟨C₃, -, h3⟩ := exists_arcCard_le (p := p) hp
    refine ⟨C₃ * C, fun n hn x ↦ ?_⟩
    have hn0 : (0 : ℝ) < n := by positivity
    have h := h3 n hn (Z.pt n) (C * (Z.m n + 1)) (fun q hq ↦ by
      have h := hC n q hq
      rw [discretePow, div_le_iff₀ (hm n)] at h
      exact h.trans_eq (by ring)) x
    rw [arcCount_eq_arcCard, ← mul_div_assoc, div_le_iff₀ (hm n)]
    rw [le_div_iff₀ hn0] at h
    exact h.trans_eq (by ring)

end MZ
