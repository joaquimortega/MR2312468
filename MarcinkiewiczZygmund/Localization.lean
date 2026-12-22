/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.PlancherelPolya

/-!
# Change of the exponent (M10)

The second Marcinkiewicz-Zygmund inequality for polynomials of degree at most `κ n` and one exponent
gives it for degree `κ' n`, `κ' < κ`, and all exponents. Lemma 14.

## Implementation notes

In `lemma14` the small degrees are treated one at a time, by a bound on the circle for the
polynomials of degree at most `n` that also covers the exponents `s < ∞`, and the finitely many
constants are added. In the passage from `L^p` to `L^∞` Nikolskii's inequality is applied with the
degree of the product polynomial itself.

-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p s : ℝ≥0∞} {Z : TriangularFamily}

/-- The second Marcinkiewicz-Zygmund inequality, for the polynomials of degree at most `κ n` in the
generation `n`, with the normalization `1 / (n + 1)`. -/
def RevIneq (Z : TriangularFamily) (p : ℝ≥0∞) (κ C : ℝ) : Prop :=
  ∀ (n : ℕ) (q : ℂ[X]), (q.natDegree : ℝ) ≤ κ * n →
    if p = ∞ then ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤ C * ⨆ j, ‖q.eval (Z.pt n j : ℂ)‖
    else circlePow p.toReal (q.eval ·) ≤
      C / (n + 1) * ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ p.toReal

/-- The integral over the circle of a polynomial of degree `0`. -/
private theorem circlePow_eval_of_natDegree_eq_zero (p : ℝ) {q : ℂ[X]} (hq : q.natDegree = 0) :
    circlePow p (q.eval ·) = 2 * π * ‖q.coeff 0‖ ^ p := by
  rw [eq_C_of_natDegree_eq_zero hq]
  simp [circlePow]

/-- A localizer of degree at most `σ n` whose integrals are `O(1 / (n + 1))`. -/
private theorem exists_localizer_mul {σ : ℝ} (hσ : 0 < σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ a : ℂ[X], (a.natDegree : ℝ) ≤ σ * n ∧ a.eval 1 = 1 ∧
      (∀ z : Circle, ‖a.eval (z : ℂ)‖ ≤ 1) ∧
      ∀ s : ℝ, 1 ≤ s → circlePow s (a.eval ·) ≤ c / (n + 1) := by
  have hm : 0 < min σ 1 := lt_min hσ one_pos
  refine ⟨8 * π / min σ 1, div_pos (by positivity) hm, fun n ↦ ?_⟩
  obtain ⟨a, hdeg, h1, hle, -, hint⟩ := exists_localizer ⌊σ * n⌋₊
  have hσn : 0 ≤ σ * n := by positivity
  refine ⟨a, le_trans (by exact_mod_cast hdeg) (Nat.floor_le hσn), h1, hle, fun s hs ↦ ?_⟩
  refine (hint s hs).trans ?_
  have h2 : min σ 1 * (n + 1) ≤ 2 * ((⌊σ * n⌋₊ : ℝ) + 1) := by
    have h3 := Nat.lt_floor_add_one (σ * n)
    have h4 : min σ 1 * n ≤ σ * n := by gcongr; exact min_le_left _ _
    have h5 := min_le_right σ 1
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌊σ * n⌋₊)]
  rw [div_div, div_le_div_iff₀ (by positivity) (mul_pos hm (by positivity))]
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * π)
  linarith

/-- The inequality for one exponent is monotone in the proportion of the degrees. -/
private theorem RevIneq.mono {κ κ' C : ℝ} (h : RevIneq Z p κ C) (hκ : κ' ≤ κ) :
    RevIneq Z p κ' C := fun n q hq ↦
  h n q (hq.trans (by gcongr))

/-- The degree of `r(z) a(w⁻¹ z)` and its values. -/
private theorem natDegree_mul_comp_le (r a : ℂ[X]) (c : ℂ) :
    (r * a.comp (Polynomial.C c * X)).natDegree ≤ r.natDegree + a.natDegree := by
  refine natDegree_mul_le.trans (Nat.add_le_add_left ?_ _)
  refine natDegree_comp_le.trans ?_
  exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans
    (mul_one _).le

/-- From `L^p`, `p < ∞`, to `L^∞`, losing a little in the degree. -/
private theorem RevIneq.exists_top (hZ : Z.IsSeparated) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {κ κ' C : ℝ} (hC : 0 < C) (hκ : κ' < κ) (h : RevIneq Z p κ C) :
    ∃ C', 0 < C' ∧ RevIneq Z ∞ κ' C' := by
  set P := p.toReal with hP
  have hP1 : 1 ≤ P := by
    rw [hP, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp' hp
  have hP0 : 0 < P := by linarith
  have hσ : 0 < κ - κ' := sub_pos.2 hκ
  obtain ⟨c, hc, hloc⟩ := exists_localizer_mul hσ
  obtain ⟨A, hA, hcount⟩ := hZ.exists_arcCount_le
  obtain ⟨C₁, hC₁, hPP⟩ := exists_sum_norm_eval_rpow_le hP0
  obtain ⟨CN, hCN, hNik⟩ := exists_norm_eval_rpow_le hP0
  set B := max (C₁ * A * (κ - κ' + 1) * c) (Z.m 0 + 1 : ℝ)
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set D := CN * (|κ| + 1) * C * B with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D ^ P⁻¹, by positivity, fun n r hr ↦ ?_⟩
  rw [ite_eq_left rfl]
  intro w
  obtain ⟨a, hadeg, ha1, hale, haint⟩ := hloc n
  set b : ℂ[X] := a.comp (Polynomial.C (w : ℂ)⁻¹ * X) with hb
  set q := r * b with hq
  have hbeval : ∀ z : ℂ, b.eval z = a.eval ((w : ℂ)⁻¹ * z) := fun z ↦ by simp [hb]
  have hqdeg : (q.natDegree : ℝ) ≤ κ * n := by
    have h1 : (q.natDegree : ℝ) ≤ r.natDegree + a.natDegree := by
      exact_mod_cast natDegree_mul_comp_le r a _
    linarith
  set M := ⨆ j, ‖r.eval (Z.pt n j : ℂ)‖ with hM
  have hrM : ∀ j, ‖r.eval (Z.pt n j : ℂ)‖ ≤ M := fun j ↦
    le_ciSup (f := fun j ↦ ‖r.eval (Z.pt n j : ℂ)‖) (finite_range _).bddAbove j
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hrM 0)
  have hsum : ∑ j, ‖b.eval (Z.pt n j : ℂ)‖ ^ P ≤ B := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : ∀ j, ‖b.eval (Z.pt 0 j : ℂ)‖ ^ P ≤ 1 := fun j ↦ by
        refine Real.rpow_le_one (norm_nonneg _) ?_ hP0.le
        rw [hbeval]
        simpa using hale (w⁻¹ * Z.pt 0 j)
      refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
      simp
    · refine le_trans ?_ (le_max_left _ _)
      set N := max a.natDegree n with hN
      have hN1 : 1 ≤ N := le_trans hn (le_max_right _ _)
      have hbdeg : b.natDegree ≤ N := by
        have := natDegree_mul_comp_le 1 a (w : ℂ)⁻¹
        rw [one_mul, natDegree_one, zero_add] at this
        exact this.trans (le_max_left _ _)
      have harc : ∀ x, (arcCard (Z.pt n) x (1 / N) : ℝ) ≤ A := by
        intro x
        refine le_trans ?_ (hcount n hn x)
        rw [arcCount_eq_arcCard]
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast le_max_right a.natDegree n
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        exact_mod_cast arcCard_mono (Z.pt n) le_rfl
          (add_le_add_right (one_div_le_one_div_of_le hn0 hnN) x)
      have hbint : circlePow P (b.eval ·) ≤ c / (n + 1) := by
        have h1 : circlePow P (b.eval ·) = circlePow P (a.eval ·) := by
          rw [← circlePow_mul_left P (a.eval ·) w⁻¹]
          simp only [hbeval, Circle.coe_inv]
        rw [h1]
        exact haint P hP1
      have hNle : (N : ℝ) ≤ (κ - κ' + 1) * (n + 1) := by
        have h1 : (N : ℝ) ≤ (κ - κ' + 1) * n := by
          rw [hN, Nat.cast_max]
          refine max_le (hadeg.trans ?_) ?_
          · gcongr; linarith
          · exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
        exact h1.trans (by gcongr; linarith)
      refine (hPP N hN1 (Z.pt n) A harc b hbdeg).trans ?_
      calc C₁ * A * N * circlePow P (b.eval ·)
          ≤ C₁ * A * ((κ - κ' + 1) * (n + 1)) * (c / (n + 1)) := by
            gcongr
            exact circlePow_nonneg _ _
        _ = C₁ * A * (κ - κ' + 1) * c := by field_simp
  have hqw : q.eval (w : ℂ) = r.eval (w : ℂ) := by
    rw [hq, eval_mul, hbeval, inv_mul_cancel₀ (Circle.coe_ne_zero w), ha1, mul_one]
  have hmain : ‖r.eval (w : ℂ)‖ ^ P ≤ D * M ^ P := by
    have h1 := hNik q.natDegree q le_rfl w
    have h2 := h n q hqdeg
    rw [ite_eq_right hp', ← hP] at h2
    have h3 : ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ P ≤ M ^ P * B := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hq, eval_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      gcongr
      exact hrM j
    have h4 : (q.natDegree : ℝ) + 1 ≤ (|κ| + 1) * (n + 1) := by
      have h5 : κ * n ≤ |κ| * n := by gcongr; exact le_abs_self _
      have h6 := abs_nonneg κ
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ n)]
    rw [← hqw]
    calc ‖q.eval (w : ℂ)‖ ^ P ≤ CN * (q.natDegree + 1) * circlePow P (q.eval ·) := h1
      _ ≤ CN * ((|κ| + 1) * (n + 1)) * (C / (n + 1) * (M ^ P * B)) := by
          gcongr
          · exact circlePow_nonneg _ _
          · exact h2.trans (by gcongr)
      _ = D * M ^ P := by rw [hD]; field_simp
  have := Real.rpow_le_rpow (by positivity) hmain (inv_nonneg.2 hP0.le)
  rwa [Real.rpow_rpow_inv (norm_nonneg _) hP0.ne', Real.mul_rpow hD0.le (by positivity),
    Real.rpow_rpow_inv hM0 hP0.ne'] at this

/-- From `L^∞` to `L^s`, `s < ∞`, losing a little in the degree. -/
private theorem RevIneq.exists_of_top (hs : 1 ≤ s) (hs' : s ≠ ∞) {κ κ' C : ℝ} (hC : 0 < C)
    (hκ : κ' < κ) (h : RevIneq Z ∞ κ C) : ∃ C', 0 < C' ∧ RevIneq Z s κ' C' := by
  set S := s.toReal with hS
  have hS1 : 1 ≤ S := by
    rw [hS, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hs' hs
  have hS0 : 0 < S := by linarith
  obtain ⟨c, hc, hloc⟩ := exists_localizer_mul (sub_pos.2 hκ)
  refine ⟨C ^ S * c, by positivity, fun n r hr ↦ ?_⟩
  rw [ite_eq_right hs', ← hS]
  obtain ⟨a, hadeg, ha1, -, haint⟩ := hloc n
  have key : ∀ w : Circle, ‖r.eval (w : ℂ)‖ ^ S ≤
      C ^ S * ∑ j, ‖r.eval (Z.pt n j : ℂ)‖ ^ S * ‖a.eval (Z.pt n j * (w : ℂ)⁻¹)‖ ^ S := by
    intro w
    set q := r * a.comp (Polynomial.C (w : ℂ)⁻¹ * X) with hq
    have hqeval : ∀ z : ℂ, q.eval z = r.eval z * a.eval (z * (w : ℂ)⁻¹) := fun z ↦ by
      simp [hq, mul_comm z]
    have hqdeg : (q.natDegree : ℝ) ≤ κ * n := by
      have h1 : (q.natDegree : ℝ) ≤ r.natDegree + a.natDegree := by
        exact_mod_cast natDegree_mul_comp_le r a _
      linarith
    have h1 := h n q hqdeg
    rw [ite_eq_left rfl] at h1
    obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ ‖q.eval (Z.pt n j : ℂ)‖)
    have h2 := h1 w
    rw [← hj₀, hqeval, mul_inv_cancel₀ (Circle.coe_ne_zero w), ha1, mul_one] at h2
    refine (Real.rpow_le_rpow (norm_nonneg _) h2 hS0.le).trans ?_
    rw [Real.mul_rpow hC.le (norm_nonneg _), hqeval, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    gcongr
    exact Finset.single_le_sum
      (f := fun j ↦ ‖r.eval (Z.pt n j : ℂ)‖ ^ S * ‖a.eval (Z.pt n j * (w : ℂ)⁻¹)‖ ^ S)
      (fun j _ ↦ by positivity) (Finset.mem_univ j₀)
  have hcont : ∀ u : Circle, IntervalIntegrable
      (fun θ : ℝ ↦ ‖a.eval ((u : ℂ) * (Circle.exp θ : ℂ)⁻¹)‖ ^ S) volume 0 (2 * π) := by
    intro u
    refine Continuous.intervalIntegrable (Continuous.rpow_const ?_ fun _ ↦ Or.inr hS0.le) _ _
    refine (a.continuous.comp (continuous_const.mul (Continuous.inv₀ ?_ ?_))).norm
    · exact continuous_subtypeVal.comp Circle.exp.continuous
    · exact fun θ ↦ Circle.coe_ne_zero _
  have hint : ∀ j ∈ Finset.univ, IntervalIntegrable (fun θ : ℝ ↦ ‖r.eval (Z.pt n j : ℂ)‖ ^ S *
      ‖a.eval (Z.pt n j * (Circle.exp θ : ℂ)⁻¹)‖ ^ S) volume 0 (2 * π) :=
    fun j _ ↦ (hcont _).const_mul _
  calc circlePow S (r.eval ·)
      ≤ ∫ θ in (0 : ℝ)..2 * π, C ^ S * ∑ j, ‖r.eval (Z.pt n j : ℂ)‖ ^ S *
          ‖a.eval (Z.pt n j * (Circle.exp θ : ℂ)⁻¹)‖ ^ S := by
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (intervalIntegrable_norm_eval_rpow hS0.le r _ _) ?_ fun θ _ ↦ key _
        simpa only [Finset.sum_apply] using
          (IntervalIntegrable.sum Finset.univ hint).const_mul (C ^ S)
    _ = C ^ S * ∑ j, ‖r.eval (Z.pt n j : ℂ)‖ ^ S * circlePow S (a.eval ·) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, ← circlePow_mul_inv S (a.eval ·) (Z.pt n j)]
        rfl
    _ ≤ C ^ S * ∑ j, ‖r.eval (Z.pt n j : ℂ)‖ ^ S * (c / (n + 1)) := by
        gcongr
        exact haint S hS1
    _ = C ^ S * c / (n + 1) * ∑ j, ‖r.eval (Z.pt n j : ℂ)‖ ^ S := by
        rw [← Finset.sum_mul]; ring

/-- A separated family is a Marcinkiewicz-Zygmund family if and only if `m_n ≥ n` and the second
inequality holds for the degrees at most `n`. -/
theorem TriangularFamily.IsSeparated.isMZ_iff (hZ : Z.IsSeparated) (hp : 1 ≤ p) :
    IsMZ p Z ↔ (∀ n, n ≤ Z.m n) ∧ ∃ C, 0 < C ∧ RevIneq Z p 1 C := by
  constructor
  · intro h
    have hm := h.le_m hp
    refine ⟨hm, ?_⟩
    obtain ⟨C, hC, hW⟩ := h
    refine ⟨C, hC, fun n q hq ↦ ?_⟩
    have hq' : q.natDegree ≤ n := by
      rw [one_mul] at hq
      exact_mod_cast hq
    have h1 := hW n q hq'
    split_ifs with htop
    · rwa [ite_eq_left htop] at h1
    · rw [ite_eq_right htop] at h1
      refine h1.2.trans ?_
      rw [discretePow, mul_div_assoc', div_mul_eq_mul_div]
      gcongr
      exact hm n
  · rintro ⟨hm, C, hC, hR⟩
    have hdeg : ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n → (q.natDegree : ℝ) ≤ 1 * n :=
      fun n q hq ↦ by
        rw [one_mul]
        exact_mod_cast hq
    by_cases htop : p = ∞
    · refine ⟨C, hC, fun n q hq ↦ ?_⟩
      have h1 := hR n q (hdeg n q hq)
      rw [ite_eq_left htop] at h1 ⊢
      exact h1
    set P := p.toReal with hP
    have hP1 : 1 ≤ P := by
      rw [hP, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono htop hp
    have hP0 : 0 < P := by linarith
    obtain ⟨C₀, hC₀, hcard⟩ := hZ.exists_card_le
    obtain ⟨A, hA, hcount⟩ := hZ.exists_arcCount_le
    obtain ⟨C₁, hC₁, hPP⟩ := exists_sum_norm_eval_rpow_le hP0
    set D := max (C * C₀) (max (C₁ * A) 1)
    have hD0 : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨D, hD0, fun n q hq ↦ ?_⟩
    rw [ite_eq_right htop, ← hP]
    have hm1 : (0 : ℝ) < Z.m n + 1 := by positivity
    have hI : 0 ≤ circlePow P (q.eval ·) := circlePow_nonneg _ _
    have hdisc0 : 0 ≤ discretePow Z P n (q.eval ·) := by
      unfold discretePow
      positivity
    have hfirst : discretePow Z P n (q.eval ·) ≤ max (C₁ * A) 1 * circlePow P (q.eval ·) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hq0 : q.natDegree = 0 := Nat.le_zero.1 hq
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hI)
        rw [one_mul, circlePow_eval_of_natDegree_eq_zero P hq0, discretePow, div_le_iff₀ hm1]
        have h1 : ∀ z : ℂ, q.eval z = q.coeff 0 := fun z ↦ by
          conv_lhs => rw [eq_C_of_natDegree_eq_zero hq0]
          rw [eval_C]
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        rw [mul_comm]
        gcongr
        exact le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi])
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hI)
        rw [discretePow, div_le_iff₀ hm1]
        have harc : ∀ x, (arcCard (Z.pt n) x (1 / n) : ℝ) ≤ A := fun x ↦ by
          rw [← arcCount_eq_arcCard]
          exact hcount n hn x
        refine (hPP n hn (Z.pt n) A harc q hq).trans ?_
        rw [mul_right_comm (C₁ * A)]
        gcongr
        exact_mod_cast (hm n).trans (Nat.le_succ _)
    constructor
    · rw [inv_mul_le_iff₀ hD0]
      exact hfirst.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hI)
    · have h1 := hR n q (hdeg n q hq)
      rw [ite_eq_right htop, ← hP] at h1
      refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hdisc0))
      rw [discretePow, mul_div_assoc', div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) hm1]
      have h2 := mul_le_mul_of_nonneg_left (hcard n)
        (show 0 ≤ C * ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ P by positivity)
      linarith

/-- From `L^p` to `L^s`, losing a little in the degree. -/
theorem RevIneq.exists_of_lt (hZ : Z.IsSeparated) (hp : 1 ≤ p) (hs : 1 ≤ s) {κ κ' C : ℝ}
    (hC : 0 < C) (hκ : κ' < κ) (h : RevIneq Z p κ C) :
    ∃ C', 0 < C' ∧ RevIneq Z s κ' C' := by
  obtain ⟨μ, hμ', hμ⟩ := exists_between hκ
  have htop : ∃ D, 0 < D ∧ RevIneq Z ∞ μ D := by
    by_cases hp' : p = ∞
    · subst hp'
      exact ⟨C, hC, h.mono hμ.le⟩
    · exact h.exists_top hZ hp hp' hC hμ
  obtain ⟨D, hD, hR⟩ := htop
  by_cases hs' : s = ∞
  · subst hs'
    exact ⟨D, hD, hR.mono hμ'.le⟩
  · exact hR.exists_of_top hs hs' hD hμ'

/-- **Lemma 14**, for all exponents: if `𝒵` is a separated Marcinkiewicz-Zygmund family for `L^p`,
then `𝒵'(n) = 𝒵([n(1 + δ)])` is one for `L^s`, `1 ≤ s ≤ ∞` (in the paper, `s = 2`). -/
theorem lemma14 (hZ : Z.IsSeparated) (hp : 1 ≤ p) (h : IsMZ p Z) {δ : ℝ} (hδ : 0 < δ)
    (hs : 1 ≤ s) : IsMZ s (Z.rescale (1 + δ)) := by
  obtain ⟨-, C, hC, hR⟩ := (hZ.isMZ_iff hp).1 h
  set κ : ℝ := (1 + δ / 2) / (1 + δ) with hκdef
  have hδ1 : 0 < 1 + δ := by linarith
  have hκ1 : κ < 1 := by
    rw [hκdef, div_lt_one hδ1]
    linarith
  obtain ⟨E, hE, hRs⟩ := hR.exists_of_lt hZ hp hs hC hκ1
  have hNle : ∀ n : ℕ, n ≤ ⌊(n : ℝ) * (1 + δ)⌋₊ := fun n ↦
    Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
  have hm := h.le_m hp
  obtain ⟨ε, hε, hsep⟩ := hZ
  have hZ' : (Z.rescale (1 + δ)).IsSeparated := by
    refine ⟨ε / (1 + δ), by positivity, fun n j k hjk ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    refine le_trans ?_ (hsep _ j k hjk)
    rw [div_div, mul_comm]
    have hN0 : 0 < ⌊(n : ℝ) * (1 + δ)⌋₊ := lt_of_lt_of_le hn (hNle n)
    gcongr
    exact Nat.floor_le (by positivity)
  -- one degree at a time, for the small degrees
  have hone : ∀ n : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ q : ℂ[X], q.natDegree ≤ n → ∀ w : Circle,
      ‖q.eval (w : ℂ)‖ ≤
        D * ⨆ j, ‖q.eval (Z.pt ⌊(n : ℝ) * (1 + δ)⌋₊ j : ℂ)‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, one_pos, fun q hq w ↦ ?_⟩
      have h1 : ∀ z : ℂ, q.eval z = q.coeff 0 := fun z ↦ by
        conv_lhs => rw [eq_C_of_natDegree_le_zero hq]
        rw [eval_C]
      simp only [h1, ciSup_const, one_mul, le_refl]
    · have hN0 : 0 < ⌊(n : ℝ) * (1 + δ)⌋₊ := lt_of_lt_of_le hn (hNle n)
      refine exists_forall_norm_eval_le_of_injective (fun j k hjk ↦ ?_)
        ((hNle n).trans (hm _))
      by_contra hne
      have h1 := hsep _ j k hne
      rw [hjk, sub_self, norm_zero] at h1
      exact h1.not_gt (div_pos hε (by exact_mod_cast hN0))
  -- all the degrees
  have hall : ∀ n : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ D', D ≤ D' → ∀ q : ℂ[X], q.natDegree ≤ n →
      if s = ∞ then ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤
        D' * ⨆ j, ‖q.eval (Z.pt ⌊(n : ℝ) * (1 + δ)⌋₊ j : ℂ)‖
      else circlePow s.toReal (q.eval ·) ≤
        D' / (n + 1) * ∑ j, ‖q.eval (Z.pt ⌊(n : ℝ) * (1 + δ)⌋₊ j : ℂ)‖ ^ s.toReal := by
    intro n
    obtain ⟨D, hD, hDq⟩ := hone n
    have hsup : ∀ q : ℂ[X], 0 ≤ ⨆ j, ‖q.eval (Z.pt ⌊(n : ℝ) * (1 + δ)⌋₊ j : ℂ)‖ :=
      fun q ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
    by_cases hs' : s = ∞
    · refine ⟨D, hD, fun D' hD' q hq ↦ ?_⟩
      rw [ite_eq_left hs']
      exact fun w ↦ (hDq q hq w).trans (mul_le_mul_of_nonneg_right hD' (hsup q))
    set S := s.toReal
    have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
    refine ⟨2 * π * D ^ S * (n + 1), by positivity, fun D' hD' q hq ↦ ?_⟩
    rw [ite_eq_right hs']
    set T := ∑ j, ‖q.eval (Z.pt ⌊(n : ℝ) * (1 + δ)⌋₊ j : ℂ)‖ ^ S
    have : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ by positivity
    have key : ∀ w : Circle, ‖q.eval (w : ℂ)‖ ^ S ≤ D ^ S * T := by
      intro w
      obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite
        (f := fun j ↦ ‖q.eval (Z.pt ⌊(n : ℝ) * (1 + δ)⌋₊ j : ℂ)‖)
      have h2 := hDq q hq w
      rw [← hj₀] at h2
      refine (Real.rpow_le_rpow (norm_nonneg _) h2 hS0).trans ?_
      rw [Real.mul_rpow hD.le (norm_nonneg _)]
      gcongr
      exact Finset.single_le_sum
        (f := fun j ↦ ‖q.eval (Z.pt ⌊(n : ℝ) * (1 + δ)⌋₊ j : ℂ)‖ ^ S)
        (fun j _ ↦ by positivity) (Finset.mem_univ j₀)
    have hint : circlePow S (q.eval ·) ≤ 2 * π * D ^ S * T := by
      refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (intervalIntegrable_norm_eval_rpow hS0 q _ _) intervalIntegrable_const
        fun θ _ ↦ key _).trans ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact le_of_eq (by ring)
    refine hint.trans ?_
    gcongr
    rwa [le_div_iff₀ (by positivity)]
  choose D hD hDq using hall
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 / δ)
  set F := E + ∑ n ∈ Finset.range n₀, D n
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range n₀, D n := Finset.sum_nonneg fun n _ ↦ (hD n).le
  have hF0 : 0 < F := add_pos_of_pos_of_nonneg hE hsum0
  refine (hZ'.isMZ_iff hs).2 ⟨fun n ↦ (hNle n).trans (hm _), F, hF0, fun n q hq ↦ ?_⟩
  have hq' : q.natDegree ≤ n := by
    rw [one_mul] at hq
    exact_mod_cast hq
  change if s = ∞ then ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤
      F * ⨆ j, ‖q.eval (Z.pt ⌊(n : ℝ) * (1 + δ)⌋₊ j : ℂ)‖
    else circlePow s.toReal (q.eval ·) ≤
      F / (n + 1) * ∑ j, ‖q.eval (Z.pt ⌊(n : ℝ) * (1 + δ)⌋₊ j : ℂ)‖ ^ s.toReal
  rcases lt_or_ge n n₀ with hn | hn
  · refine hDq n F ?_ q hq'
    have := Finset.single_le_sum (fun i _ ↦ (hD i).le) (Finset.mem_range.2 hn)
    linarith
  set N := ⌊(n : ℝ) * (1 + δ)⌋₊
  have hqN : (q.natDegree : ℝ) ≤ κ * N := by
    have h1 : (n : ℝ) * (1 + δ) < N + 1 := Nat.lt_floor_add_one _
    have h2 : 2 ≤ (n : ℝ) * δ := by
      rw [← div_le_iff₀ hδ]
      exact hn₀.trans (by exact_mod_cast hn)
    have h3 : (q.natDegree : ℝ) ≤ n := by exact_mod_cast hq'
    refine h3.trans ?_
    rw [hκdef, div_mul_eq_mul_div, le_div_iff₀ hδ1]
    have h4 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1 + δ / 2 by linarith)
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + δ by linarith)
    nlinarith
  have h1 := hRs N q hqN
  have hEF : E ≤ F := by linarith
  split_ifs with hs'
  · rw [ite_eq_left hs'] at h1
    exact fun w ↦ (h1 w).trans (mul_le_mul_of_nonneg_right hEF
      (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
  · rw [ite_eq_right hs'] at h1
    refine h1.trans ?_
    gcongr
    exact hNle n

end MZ
