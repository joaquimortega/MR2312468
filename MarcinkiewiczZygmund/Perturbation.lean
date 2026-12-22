/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Bernstein
public import MarcinkiewiczZygmund.PlancherelPolya

/-!
# Stability under perturbations, and separated subfamilies (M05)

Lemma 12 and Theorem 11.

## Implementation notes

* Lemma 12, `p < ∞`: `ε = 1 / (π K)` with `K = max 1 (3 C₁ C₂ C²)`, where `C₁`, `C₂` are the
  constants of `exists_arcCard_le` and `exists_sum_norm_eval_rpow_le`; then `C' = 2 ^ p C`.
  For `p = ∞`: `ε = 1 / (π C)` and `C' = 2 C`.
* Theorem 11: the separated set is a set of maximal cardinality among the `ε / n`-separated sets of
  indices, so for `n = 0` it is the whole generation (there is no condition, as `ε / 0 = 0`).
  Lemma 12 is applied to the indexed family `z_{n,σ(j)}`, with repetitions.
* The bound `n ≤ m'_n` for the subfamily comes from the second inequality, applied to a nonzero
  polynomial vanishing on the generation.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ≥0∞} {Z : TriangularFamily}

/-! ## Small perturbations of points of the circle -/

/-- The mean value inequality along an arc of the circle. -/
private lemma exists_norm_eval_sub_le (q : ℂ[X]) (z : Circle) (t : ℝ) :
    ∃ u : ℝ, |u| ≤ |t| ∧ ‖q.eval ((z * Circle.exp t : Circle) : ℂ) - q.eval (z : ℂ)‖ ≤
      |t| * ‖q.derivative.eval ((z * Circle.exp u : Circle) : ℂ)‖ := by
  set g : ℝ → ℂ := fun s ↦ (z : ℂ) * Complex.exp ((s * t : ℝ) * Complex.I) with hg
  have hgc : ∀ s, g s = ((z * Circle.exp (s * t) : Circle) : ℂ) := fun s ↦ by
    simp [hg, Circle.coe_exp]
  have hder : ∀ s : ℝ, HasDerivAt (fun s ↦ q.eval (g s))
      (q.derivative.eval (g s) * (g s * ((t : ℂ) * Complex.I))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ ↦ ((s * t : ℝ) : ℂ) * Complex.I) ((t : ℂ) * Complex.I) s := by
      have := (((hasDerivAt_id s).mul_const t).ofReal_comp).mul_const Complex.I
      simpa using this
    have h2 : HasDerivAt g (g s * ((t : ℂ) * Complex.I)) s := by
      have := h1.cexp.const_mul (z : ℂ)
      simpa only [hg, mul_assoc] using this
    exact (q.hasDerivAt (g s)).comp s h2
  have hcont : Continuous fun s : ℝ ↦ ‖q.derivative.eval (g s)‖ := by
    refine (q.derivative.continuous.comp ?_).norm
    rw [hg]
    fun_prop
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (zero_le_one' ℝ)) hcont.continuousOn
  refine ⟨s₀ * t, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hs₀.1]
    exact mul_le_of_le_one_left (abs_nonneg t) hs₀.2
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := |t| * ‖q.derivative.eval (g s₀)‖) (fun s _ ↦ (hder s).hasDerivWithinAt)
    (fun s hs ↦ ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · simpa [hgc] using this
  have : ‖g s‖ = 1 := by rw [hgc]; exact Circle.norm_coe _
  rw [norm_mul, norm_mul (g s), this, one_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (hmax hs) (abs_nonneg t)

/-- Moving every point by an angle at most `δ` moves it at most into the concentric arc. -/
private lemma arcCard_le_of_perturb {ι : Type} [Finite ι] {z w : ι → Circle} {u : ι → ℝ} {δ : ℝ}
    (hw : ∀ j, w j = z j * Circle.exp (u j)) (hu : ∀ j, |u j| ≤ δ) (x L : ℝ) :
    arcCard w x L ≤ arcCard z (x - δ) (L + 2 * δ) := by
  refine Nat.card_le_card_of_injective (Subtype.map id fun j ⟨s, hs, hsj⟩ ↦
    ⟨s - u j, ?_, ?_⟩) (Subtype.map_injective _ Function.injective_id)
  · have := abs_le.1 (hu j)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · change Circle.exp (s - u j) = z j
    rw [Circle.exp_sub, hsj, hw, mul_div_cancel_right]

/-- Arcs of length `2 / n` are covered by three arcs of length `1 / n`. -/
private lemma arcCard_two_div_le {ι : Type} [Finite ι] {z : ι → Circle} {n : ℕ} (hn : 1 ≤ n)
    {A : ℝ} (hA : ∀ x, (arcCard z x (1 / n) : ℝ) ≤ A) (x : ℝ) :
    (arcCard z x (2 / n) : ℝ) ≤ 3 * A := by
  have h : (2 : ℝ) / n < (3 : ℕ) * (1 / n) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.cast_ofNat, mul_one_div]
    gcongr
    norm_num
  simpa using arcCard_le_mul h hA x

/-- If `a - b` is small in `ℓ^P`, then the `ℓ^P` norms of `a` and `b` are comparable. -/
private lemma sum_norm_rpow_comparable {ι : Type*} [Fintype ι] {P : ℝ} (hP : 1 ≤ P) (a b : ι → ℂ)
    (h : ∑ j, ‖a j - b j‖ ^ P ≤ (1 / 2) ^ P * ∑ j, ‖a j‖ ^ P) :
    ∑ j, ‖b j‖ ^ P ≤ 2 ^ P * ∑ j, ‖a j‖ ^ P ∧ ∑ j, ‖a j‖ ^ P ≤ 2 ^ P * ∑ j, ‖b j‖ ^ P := by
  have hP0 : 0 < P := by linarith
  have hsum : ∀ c : ι → ℂ, 0 ≤ ∑ j, ‖c j‖ ^ P := fun c ↦
    Finset.sum_nonneg fun j _ ↦ by positivity
  set N : (ι → ℂ) → ℝ := fun c ↦ (∑ j, ‖c j‖ ^ P) ^ (1 / P) with hN
  have hN0 : ∀ c, 0 ≤ N c := fun c ↦ Real.rpow_nonneg (hsum c) _
  have hNP : ∀ c, N c ^ P = ∑ j, ‖c j‖ ^ P := fun c ↦ by
    simp only [hN, one_div]
    exact Real.rpow_inv_rpow (hsum c) hP0.ne'
  have htri : ∀ c d e : ι → ℂ, (∀ j, ‖c j‖ ≤ ‖d j‖ + ‖e j‖) → N c ≤ N d + N e := by
    intro c d e hcde
    refine le_trans ?_ (Real.Lp_add_le_of_nonneg Finset.univ hP (f := fun j ↦ ‖d j‖)
      (g := fun j ↦ ‖e j‖) (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _))
    exact Real.rpow_le_rpow (hsum c) (Finset.sum_le_sum fun j _ ↦
      Real.rpow_le_rpow (norm_nonneg _) (hcde j) hP0.le) (by positivity)
  have hd : N (a - b) ≤ 1 / 2 * N a := by
    refine (Real.rpow_le_rpow_iff (hN0 _) (mul_nonneg (by norm_num) (hN0 _)) hP0).1 ?_
    rw [Real.mul_rpow (by norm_num) (hN0 _), hNP, hNP]
    exact h
  have h1 : N b ≤ N a + N (a - b) := htri _ _ _ fun j ↦ by
    simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' (b j) (a j)
  have h2 : N a ≤ N b + N (a - b) := htri _ _ _ fun j ↦ by
    simpa using norm_le_norm_add_norm_sub' (a j) (b j)
  have key : ∀ c d : ι → ℂ, N c ≤ 2 * N d → ∑ j, ‖c j‖ ^ P ≤ 2 ^ P * ∑ j, ‖d j‖ ^ P := by
    intro c d hcd
    rw [← hNP, ← hNP, ← Real.mul_rpow (by norm_num) (hN0 _)]
    exact Real.rpow_le_rpow (hN0 _) hcd hP0.le
  exact ⟨key _ _ (by linarith [hN0 a]), key _ _ (by linarith)⟩

/-! ## Lemma 12 -/

/-- The case `p = ∞` of Lemma 12. -/
private lemma lemma12_top {C : ℝ} (hC : 0 < C) :
    ∃ ε C' : ℝ, 0 < ε ∧ 0 < C' ∧ ∀ Z : TriangularFamily, IsMZWith ∞ C Z →
      ∀ pt' : (n : ℕ) → Fin (Z.m n + 1) → Circle,
        (∀ n j, ‖(Z.pt n j : ℂ) - pt' n j‖ ≤ ε / n) → IsMZWith ∞ C' ⟨Z.m, pt'⟩ := by
  refine ⟨1 / (π * C), 2 * C, by positivity, by positivity, fun Z hZ pt' hpt n q hq ↦ ?_⟩
  simp only [↓reduceIte]
  intro z
  have hZq := hZ n q hq
  simp only [↓reduceIte] at hZq
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) q.continuous.norm.continuousOn
  set w : Circle := ⟨w₀, hw₀⟩
  set M := ‖q.eval (w : ℂ)‖
  have hM' : ∀ v : Circle, ‖q.eval (v : ℂ)‖ ≤ M := fun v ↦ hmax v.property
  set S := ⨆ j, ‖q.eval (pt' n j : ℂ)‖
  have hdiff : ∀ j, ‖q.eval (Z.pt n j : ℂ)‖ ≤ S + π / 2 * (1 / (π * C)) * M := by
    intro j
    obtain ⟨t, ht, htj⟩ := exists_eq_mul_circleExp_of_norm_le (hpt n j)
    obtain ⟨u, -, hu⟩ := exists_norm_eval_sub_le q (Z.pt n j) t
    rw [← htj] at hu
    have htn : |t| * n ≤ π / 2 * (1 / (π * C)) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, Nat.cast_zero, mul_zero]
        positivity
      have hn : (0 : ℝ) < n := by exact_mod_cast h0
      rwa [← le_div_iff₀ hn, mul_div_assoc]
    have h1 : ‖q.eval (pt' n j : ℂ) - q.eval (Z.pt n j : ℂ)‖ ≤ π / 2 * (1 / (π * C)) * M := by
      refine hu.trans ?_
      refine (mul_le_mul_of_nonneg_left (theorem4_sup hq hM' _) (abs_nonneg t)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right htn (norm_nonneg _)
    have h2 : ‖q.eval (pt' n j : ℂ)‖ ≤ S :=
      le_ciSup (f := fun j ↦ ‖q.eval (pt' n j : ℂ)‖) (finite_range _).bddAbove j
    have h3 := norm_le_norm_add_norm_sub (q.eval (pt' n j : ℂ)) (q.eval (Z.pt n j : ℂ))
    linarith
  have hMS : M ≤ C * (S + π / 2 * (1 / (π * C)) * M) :=
    (hZq w).trans (mul_le_mul_of_nonneg_left (ciSup_le hdiff) hC.le)
  have hhalf : C * (S + π / 2 * (1 / (π * C)) * M) = C * S + M / 2 := by
    field_simp
  refine (hM' z).trans ?_
  change M ≤ 2 * C * S
  linarith

/-- The case `p < ∞` of Lemma 12, for a real exponent `P`. -/
private lemma lemma12_fin {P : ℝ} (hP : 1 ≤ P) {C : ℝ} (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Z : TriangularFamily),
      (∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n →
        C⁻¹ * discretePow Z P n (q.eval ·) ≤ circlePow P (q.eval ·) ∧
          circlePow P (q.eval ·) ≤ C * discretePow Z P n (q.eval ·)) →
      ∀ pt' : (n : ℕ) → Fin (Z.m n + 1) → Circle,
        (∀ n j, ‖(Z.pt n j : ℂ) - pt' n j‖ ≤ ε / n) →
        ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n →
          ∑ j, ‖q.eval (Z.pt n j : ℂ) - q.eval (pt' n j : ℂ)‖ ^ P ≤
            (1 / 2) ^ P * ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ P := by
  have hP0 : 0 < P := by linarith
  obtain ⟨C₁, hC₁, harc⟩ := exists_arcCard_le hP
  obtain ⟨C₂, hC₂, hsum⟩ := exists_sum_norm_eval_rpow_le hP0
  set K : ℝ := max 1 (3 * C₁ * C₂ * C ^ 2)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  refine ⟨1 / (π * K), by positivity, fun Z hZ pt' hpt n q hq ↦ ?_⟩
  have hsum0 : 0 ≤ ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ P :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  choose t ht htj using fun j ↦ exists_eq_mul_circleExp_of_norm_le (hpt n j)
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have : ∀ j, pt' n j = Z.pt n j := fun j ↦ by
      have h := ht j
      rw [h0, Nat.cast_zero, div_zero, mul_zero, abs_nonpos_iff] at h
      rw [htj j, h, Circle.exp_zero, mul_one]
    simp only [this, sub_self, norm_zero, Real.zero_rpow hP0.ne', Finset.sum_const_zero]
    positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast h0
  set δ : ℝ := π / 2 * (1 / (π * K) / n) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδn : δ ≤ 1 / (2 * n) := by
    have : δ = 1 / (2 * n) / K := by rw [hδ]; field_simp
    rw [this]
    exact div_le_self (by positivity) hK1
  choose u hu hdiff using fun j ↦ exists_norm_eval_sub_le q (Z.pt n j) (t j)
  set w : Fin (Z.m n + 1) → Circle := fun j ↦ Z.pt n j * Circle.exp (u j)
  have hM : (0 : ℝ) < Z.m n + 1 := by positivity
  set A : ℝ := C₁ * (C * (Z.m n + 1)) / n with hA
  have hZA : ∀ x, (arcCard (Z.pt n) x (1 / n) : ℝ) ≤ A := by
    refine harc n h0 (Z.pt n) _ fun r hr ↦ ?_
    have h := (hZ n r hr).1
    rw [inv_mul_le_iff₀ hC, discretePow, div_le_iff₀ hM] at h
    linarith
  have hwA : ∀ x, (arcCard w x (1 / n) : ℝ) ≤ 3 * A := by
    intro x
    have h1 := arcCard_le_of_perturb (z := Z.pt n) (w := w) (u := u) (δ := 1 / (2 * n))
      (fun _ ↦ rfl) (fun j ↦ (hu j).trans ((ht j).trans hδn)) x (1 / n)
    have h2 : (1 : ℝ) / n + 2 * (1 / (2 * n)) = 2 / n := by field_simp; ring
    rw [h2] at h1
    exact (Nat.cast_le.2 h1).trans (arcCard_two_div_le h0 hZA _)
  have hq' : q.derivative.natDegree ≤ n :=
    (natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans hq)
  have h1 : ∑ j, ‖q.derivative.eval (w j : ℂ)‖ ^ P ≤
      C₂ * (3 * A) * n * ((n : ℝ) ^ P * circlePow P (q.eval ·)) := by
    refine (hsum n h0 w _ hwA q.derivative hq').trans ?_
    exact mul_le_mul_of_nonneg_left (theorem4 hP0 hq) (by positivity)
  have h2 : ∀ j, ‖q.eval (Z.pt n j : ℂ) - q.eval (pt' n j : ℂ)‖ ^ P ≤
      δ ^ P * ‖q.derivative.eval (w j : ℂ)‖ ^ P := by
    intro j
    rw [← Real.mul_rpow hδ0 (norm_nonneg _), norm_sub_rev, htj j]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((hdiff j).trans (mul_le_mul_of_nonneg_right (ht j) (norm_nonneg _))) hP0.le
  have hcirc : circlePow P (q.eval ·) ≤
      C * ((∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ P) / (Z.m n + 1)) := (hZ n q hq).2
  have hδP : δ ^ P * (n : ℝ) ^ P ≤ (1 / 2) ^ P * (1 / K) := by
    rw [← Real.mul_rpow hδ0 hn.le]
    have e : δ * n = 1 / 2 * (1 / K) := by rw [hδ]; field_simp
    rw [e, Real.mul_rpow (by norm_num) (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hK' : 1 / K ≤ 1 := (div_le_one hK0).2 hK1
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < 1 / K) hK' hP
  calc ∑ j, ‖q.eval (Z.pt n j : ℂ) - q.eval (pt' n j : ℂ)‖ ^ P
      ≤ δ ^ P * ∑ j, ‖q.derivative.eval (w j : ℂ)‖ ^ P := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ h2 j
    _ ≤ δ ^ P * (C₂ * (3 * A) * n * ((n : ℝ) ^ P * circlePow P (q.eval ·))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = δ ^ P * (n : ℝ) ^ P * (3 * C₁ * C₂ * C * (Z.m n + 1) * circlePow P (q.eval ·)) := by
        rw [hA]; field_simp
    _ ≤ (1 / 2) ^ P * (1 / K) * (3 * C₁ * C₂ * C * (Z.m n + 1) *
          (C * ((∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ P) / (Z.m n + 1)))) := by
        refine mul_le_mul hδP (mul_le_mul_of_nonneg_left hcirc (by positivity))
          (mul_nonneg (by positivity) (circlePow_nonneg _ _)) (by positivity)
    _ = (1 / 2) ^ P * ((3 * C₁ * C₂ * C ^ 2) / K) *
          ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ P := by
        field_simp
    _ ≤ (1 / 2) ^ P * 1 * ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ P := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsum0
        exact (div_le_one hK0).2 (le_max_right _ _)
    _ = (1 / 2) ^ P * ∑ j, ‖q.eval (Z.pt n j : ℂ)‖ ^ P := by rw [mul_one]

/-- **Lemma 12.** There are `ε > 0` and `C'`, depending only on `p` and `C`, such that a
perturbation `𝒵^*` with `|z_{n,j} - z^*_{n,j}| ≤ ε / n` of a Marcinkiewicz-Zygmund family with
constant `C` is a Marcinkiewicz-Zygmund family with constant `C'`. -/
theorem lemma12 (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C) :
    ∃ ε C' : ℝ, 0 < ε ∧ 0 < C' ∧ ∀ Z : TriangularFamily, IsMZWith p C Z →
      ∀ pt' : (n : ℕ) → Fin (Z.m n + 1) → Circle,
        (∀ n j, ‖(Z.pt n j : ℂ) - pt' n j‖ ≤ ε / n) → IsMZWith p C' ⟨Z.m, pt'⟩ := by
  rcases eq_or_ne p ∞ with rfl | htop
  · exact lemma12_top hC
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
  obtain ⟨ε, hε, h⟩ := lemma12_fin hP hC
  refine ⟨ε, 2 ^ p.toReal * C, hε, by positivity, fun Z hZ pt' hpt n q hq ↦ ?_⟩
  have hZ' : ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n →
      C⁻¹ * discretePow Z p.toReal n (q.eval ·) ≤ circlePow p.toReal (q.eval ·) ∧
        circlePow p.toReal (q.eval ·) ≤ C * discretePow Z p.toReal n (q.eval ·) := by
    intro n q hq
    have := hZ n q hq
    simpa only [htop, ↓reduceIte] using this
  simp only [htop, ↓reduceIte]
  obtain ⟨h1, h2⟩ := sum_norm_rpow_comparable hP _ _ (h Z hZ' pt' hpt n q hq)
  have hM : (0 : ℝ) < Z.m n + 1 := by positivity
  have hD1 : discretePow ⟨Z.m, pt'⟩ p.toReal n (q.eval ·) ≤
      2 ^ p.toReal * discretePow Z p.toReal n (q.eval ·) := by
    unfold discretePow
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hM.le
  have hD2 : discretePow Z p.toReal n (q.eval ·) ≤
      2 ^ p.toReal * discretePow ⟨Z.m, pt'⟩ p.toReal n (q.eval ·) := by
    unfold discretePow
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 hM.le
  constructor
  · refine le_trans ?_ (hZ' n q hq).1
    rw [mul_inv_rev, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [inv_mul_le_iff₀ (by positivity)]
  · refine (hZ' n q hq).2.trans ?_
    rw [mul_comm (2 ^ p.toReal), mul_assoc]
    exact mul_le_mul_of_nonneg_left hD2 hC.le

/-! ## Theorem 11 -/

/-- A maximal `δ`-separated subset `E` of a finite family, with a map `σ` to `E` that moves every
point at most `δ`. -/
private lemma exists_separated_subset {M : ℕ} (z : Fin (M + 1) → Circle) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (E : Finset (Fin (M + 1))) (σ : Fin (M + 1) → Fin (M + 1)), (∀ j, σ j ∈ E) ∧
      (∀ j, ‖(z j : ℂ) - z (σ j)‖ ≤ δ) ∧
      ∀ j ∈ E, ∀ k ∈ E, j ≠ k → δ ≤ ‖(z j : ℂ) - z k‖ := by
  set S : Finset (Finset (Fin (M + 1))) := Finset.univ.filter fun E ↦
    ∀ j ∈ E, ∀ k ∈ E, j ≠ k → δ ≤ ‖(z j : ℂ) - z k‖ with hS
  have hne : S.Nonempty := ⟨∅, by simp [hS]⟩
  obtain ⟨E, hE, hmax⟩ := S.exists_max_image Finset.card hne
  have hEsep : ∀ j ∈ E, ∀ k ∈ E, j ≠ k → δ ≤ ‖(z j : ℂ) - z k‖ := by
    simpa [hS] using hE
  have h : ∀ j, ∃ k ∈ E, ‖(z j : ℂ) - z k‖ ≤ δ := by
    intro j
    by_cases hj : j ∈ E
    · exact ⟨j, hj, by simpa using hδ⟩
    by_contra hcon
    push Not at hcon
    have hins : insert j E ∈ S := by
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact absurd rfl hab
      · exact (hcon b hb).le
      · rw [norm_sub_rev]
        exact (hcon a ha).le
      · exact hEsep a ha b hb hab
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  choose σ hσ hσd using h
  exact ⟨E, σ, hσ, hσd, hEsep⟩

/-- The points of a generation within `ε / n` of one of them lie in an arc of length `2 / n`. -/
private lemma card_near_le {ι : Type} [Finite ι] {z : ι → Circle} {n : ℕ} (hn : 1 ≤ n)
    {ε A : ℝ} (hε : ε ≤ 1 / π) (hA : ∀ x, (arcCard z x (1 / n) : ℝ) ≤ A) (w : Circle)
    (s : Finset ι) (hs : ∀ j ∈ s, ‖(z j : ℂ) - w‖ ≤ ε / n) : (s.card : ℝ) ≤ 3 * A := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨θ, -, hθ⟩ := exists_eq_mul_circleExp w 1
  rw [one_mul] at hθ
  have hsub : s.card ≤ arcCard z (θ - 1 / n) (2 / n) := by
    have : ∀ j ∈ s, ∃ t ∈ Ioo (θ - 1 / n) (θ - 1 / n + 2 / n), Circle.exp t = z j := by
      intro j hj
      obtain ⟨t, ht, htj⟩ := exists_eq_mul_circleExp_of_norm_le (z := w) (w := z j) (δ := ε / n)
        (by rw [norm_sub_rev]; exact hs j hj)
      have ht' : |t| < 1 / n := by
        have h1 : π / 2 * (ε / n) ≤ π / 2 * (1 / π / n) := by gcongr
        have h2 : π / 2 * (1 / π / n) = 1 / n / 2 := by field_simp
        have h3 : (0 : ℝ) < 1 / n := by positivity
        linarith
      have := abs_lt.1 ht'
      have h4 : θ - 1 / n + 2 / n = θ + 1 / n := by ring
      refine ⟨θ + t, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Circle.exp_add, ← hθ, htj]
    calc s.card = Nat.card s := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ _ := Nat.card_le_card_of_injective
          (fun j : s ↦ (⟨j.val, this j.val j.property⟩ :
            {j : ι // ∃ t ∈ Ioo (θ - 1 / n) (θ - 1 / n + 2 / n), Circle.exp t = z j}))
          fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  exact (Nat.cast_le.2 hsub).trans (arcCard_two_div_le hn hA _)

/-- The second inequality for the family with moved points, rewritten on the subfamily: each point
of the subfamily is the image of at most `3 B` points. -/
private lemma circlePow_le_of_fibres {P C' ε B : ℝ} (hC' : 0 < C') {n : ℕ} (hn : 1 ≤ n)
    (hε : ε ≤ 1 / π) (Z Z' : TriangularFamily)
    (e : (n : ℕ) → Fin (Z'.m n + 1) → Fin (Z.m n + 1))
    (σ : (n : ℕ) → Fin (Z.m n + 1) → Fin (Z.m n + 1))
    (hpt : ∀ n k, Z'.pt n k = Z.pt n (e n k)) (hσ : ∀ n j, ∃ k, e n k = σ n j)
    (hnear : ∀ n j, ‖(Z.pt n j : ℂ) - Z.pt n (σ n j)‖ ≤ ε / n)
    (hZB : ∀ x, (arcCard (Z.pt n) x (1 / n) : ℝ) ≤ B) (r : ℂ[X])
    (hstar : circlePow P (r.eval ·) ≤
      C' * ((∑ j, ‖r.eval (Z.pt n (σ n j) : ℂ)‖ ^ P) / (Z.m n + 1))) :
    circlePow P (r.eval ·) ≤
      C' * ((3 * B * ∑ k, ‖r.eval (Z'.pt n k : ℂ)‖ ^ P) / (Z.m n + 1)) := by
  choose τ hτ using hσ n
  have hfib : ∑ j, ‖r.eval (Z.pt n (σ n j) : ℂ)‖ ^ P ≤
      3 * B * ∑ k, ‖r.eval (Z'.pt n k : ℂ)‖ ^ P := by
    rw [← Finset.sum_fiberwise Finset.univ τ, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : ∀ j ∈ Finset.univ.filter (τ · = k),
        ‖r.eval (Z.pt n (σ n j) : ℂ)‖ ^ P = ‖r.eval (Z'.pt n k : ℂ)‖ ^ P := by
      intro j hj
      rw [← hτ j, (Finset.mem_filter.1 hj).2, hpt]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine card_near_le hn hε hZB (Z'.pt n k) _ fun j hj ↦ ?_
    rw [hpt, ← (Finset.mem_filter.1 hj).2, hτ]
    exact hnear n j
  refine hstar.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfib ?_) hC'.le)
  positivity

/-- The case `p < ∞` of Theorem 11: the subfamily satisfies the two inequalities if it is separated
and the family obtained by moving every point to a near point of the subfamily is
Marcinkiewicz-Zygmund. -/
private lemma theorem11_fin {P : ℝ} (hP : 1 ≤ P) {C C' ε : ℝ} (hC : 0 < C) (hC' : 0 < C')
    (hε : ε ≤ 1 / π) (Z Z' : TriangularFamily) (hsep : Z'.IsSeparated)
    (hZ : ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n →
      C⁻¹ * discretePow Z P n (q.eval ·) ≤ circlePow P (q.eval ·))
    (σ : (n : ℕ) → Fin (Z.m n + 1) → Fin (Z.m n + 1))
    (e : (n : ℕ) → Fin (Z'.m n + 1) → Fin (Z.m n + 1))
    (hpt : ∀ n k, Z'.pt n k = Z.pt n (e n k)) (hσ : ∀ n j, ∃ k, e n k = σ n j)
    (hnear : ∀ n j, ‖(Z.pt n j : ℂ) - Z.pt n (σ n j)‖ ≤ ε / n)
    (hstar : ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n → circlePow P (q.eval ·) ≤
      C' * ((∑ j, ‖q.eval (Z.pt n (σ n j) : ℂ)‖ ^ P) / (Z.m n + 1))) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (q : ℂ[X]), q.natDegree ≤ n →
      K⁻¹ * discretePow Z' P n (q.eval ·) ≤ circlePow P (q.eval ·) ∧
        circlePow P (q.eval ·) ≤ K * discretePow Z' P n (q.eval ·) := by
  have hP0 : 0 < P := by linarith
  obtain ⟨C₁, hC₁, harc⟩ := exists_arcCard_le hP
  obtain ⟨C₂, hC₂, hsum⟩ := exists_sum_norm_eval_rpow_le hP0
  obtain ⟨Cs, hCs, hcard⟩ := hsep.exists_card_le
  obtain ⟨A, hA, hcount⟩ := hsep.exists_arcCount_le
  set K₁ : ℝ := 6 * C' * C₁ * C * Cs with hK₁
  set K₂ : ℝ := C₂ * A
  set K : ℝ := max (2 * π) (max K₁ K₂)
  have hπK : 2 * π ≤ K := le_max_left _ _
  have hK1K : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK2K : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK1 : 1 ≤ K := le_trans (by linarith [Real.pi_gt_three]) hπK
  have hK0 : 0 < K := by linarith
  refine ⟨K, hK0, fun n q hq ↦ ?_⟩
  have hD0 : ∀ q : ℂ[X], 0 ≤ discretePow Z' P n (q.eval ·) := fun q ↦
    div_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity) (by positivity)
  suffices h : circlePow P (q.eval ·) ≤ K * discretePow Z' P n (q.eval ·) ∧
      discretePow Z' P n (q.eval ·) ≤ K * circlePow P (q.eval ·) by
    exact ⟨(inv_mul_le_iff₀ hK0).2 h.2, h.1⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hq0 : q.natDegree = 0 := Nat.le_zero.1 hq
    set c := ‖q.coeff 0‖ ^ P
    have hc : 0 ≤ c := by positivity
    have hval (z : ℂ) : ‖q.eval z‖ ^ P = c := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hq0]
      rw [eval_C]
    have hcirc : circlePow P (q.eval ·) = 2 * π * c := circlePow_eval_of_natDegree_eq_zero P hq0
    have hD : discretePow Z' P 0 (q.eval ·) = c := by
      simp only [discretePow, hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [hD, hcirc]
    refine ⟨mul_le_mul_of_nonneg_right hπK hc, ?_⟩
    have h1 : c ≤ 2 * π * c := le_mul_of_one_le_left hc (by linarith [Real.pi_gt_three])
    exact h1.trans (le_mul_of_one_le_left (by positivity) hK1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : (0 : ℝ) < Z.m n + 1 := by positivity
  have hM' : (0 : ℝ) < Z'.m n + 1 := by positivity
  set B : ℝ := C₁ * (C * (Z.m n + 1)) / n with hB
  have hZB : ∀ x, (arcCard (Z.pt n) x (1 / n) : ℝ) ≤ B := by
    refine harc n hn (Z.pt n) _ fun r hr ↦ ?_
    have h := hZ n r hr
    rw [inv_mul_le_iff₀ hC, discretePow, div_le_iff₀ hM] at h
    linarith
  have hm : (Z'.m n + 1 : ℝ) ≤ 2 * Cs * n := by
    refine (hcard n).trans ?_
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hCs.le
  -- the second inequality
  have hupper : ∀ r : ℂ[X], r.natDegree ≤ n →
      circlePow P (r.eval ·) ≤ K₁ * discretePow Z' P n (r.eval ·) := fun r hr ↦ by
    refine (circlePow_le_of_fibres hC' hn hε Z Z' e σ hpt hσ hnear hZB r (hstar n r hr)).trans ?_
    set S := ∑ k, ‖r.eval (Z'.pt n k : ℂ)‖ ^ P
    have : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by positivity
    calc C' * ((3 * B * S) / (Z.m n + 1))
        = 3 * C' * C₁ * C * S / n := by rw [hB]; field_simp
      _ ≤ K₁ * (S / (Z'.m n + 1)) := by
          rw [hK₁, mul_div_assoc', div_le_div_iff₀ hn0 hM']
          have h0 : 0 ≤ 3 * C' * C₁ * C * S := by positivity
          exact (mul_le_mul_of_nonneg_left hm h0).trans_eq (by ring)
  refine ⟨(hupper q hq).trans (mul_le_mul_of_nonneg_right hK1K (hD0 q)), ?_⟩
  -- there are more than `n` points in the generation `n` of the subfamily
  have hnm : n ≤ Z'.m n := by
    by_contra hcon
    obtain ⟨r, hr0, hr, hzero⟩ := exists_ne_zero_natDegree_le_of_card_le (Z'.pt n)
      (n := n) (by omega)
    have h := hupper r hr
    simp only [discretePow, hzero, norm_zero, Real.zero_rpow hP0.ne', Finset.sum_const_zero,
      zero_div, mul_zero] at h
    exact (circlePow_eval_pos hP0 hr0).not_ge h
  have hZ'A : ∀ x, (arcCard (Z'.pt n) x (1 / n) : ℝ) ≤ A := fun x ↦ by
    rw [← arcCount_eq_arcCard]
    exact hcount n hn x
  have h := hsum n hn (Z'.pt n) A hZ'A q hq
  have hc0 := circlePow_nonneg P (q.eval ·)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK2K hc0)
  rw [discretePow, div_le_iff₀ hM']
  have hnm' : (n : ℝ) ≤ Z'.m n + 1 := by exact_mod_cast hnm.trans (Nat.le_succ _)
  refine h.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hnm' (by positivity)

/-- **Theorem 11.** A Marcinkiewicz-Zygmund family contains a separated Marcinkiewicz-Zygmund
subfamily. -/
theorem theorem11 (hp : 1 ≤ p) (h : IsMZ p Z) :
    ∃ Z' : TriangularFamily, Z'.IsSubfamily Z ∧ Z'.IsSeparated ∧ IsMZ p Z' := by
  obtain ⟨C, hC, hZ⟩ := h
  obtain ⟨ε₀, C', hε₀, hC', hpert⟩ := lemma12 hp hC
  set ε := min ε₀ (1 / π)
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  choose E σ hσ hnear hEsep using fun n ↦
    exists_separated_subset (Z.pt n) (δ := ε / n) (by positivity)
  have hE : ∀ n, (E n).card - 1 + 1 = (E n).card := fun n ↦
    Nat.sub_add_cancel (Finset.card_pos.2 ⟨_, hσ n 0⟩)
  set eqv : (n : ℕ) → Fin ((E n).card - 1 + 1) ≃ E n := fun n ↦
    (finCongr (hE n)).trans (E n).equivFin.symm
  set e : (n : ℕ) → Fin ((E n).card - 1 + 1) → Fin (Z.m n + 1) := fun n k ↦ (eqv n k).val with he
  set Z' : TriangularFamily := ⟨fun n ↦ (E n).card - 1, fun n k ↦ Z.pt n (e n k)⟩
  have hinj : ∀ n, Function.Injective (e n) := fun n ↦
    Subtype.val_injective.comp (eqv n).injective
  have hsurj : ∀ n j, ∃ k, e n k = σ n j := fun n j ↦
    ⟨(eqv n).symm ⟨σ n j, hσ n j⟩, by simp [he]⟩
  have hsub : Z'.IsSubfamily Z := fun n ↦ range_comp_subset_range (e n) (Z.pt n)
  have hsep : Z'.IsSeparated := ⟨ε, hε, fun n j k hjk ↦
    hEsep n _ (eqv n j).property _ (eqv n k).property ((hinj n).ne hjk)⟩
  have hstar : IsMZWith p C' ⟨Z.m, fun n j ↦ Z.pt n (σ n j)⟩ :=
    hpert Z hZ _ fun n j ↦ (hnear n j).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  refine ⟨Z', hsub, hsep, ?_⟩
  rcases eq_or_ne p ∞ with rfl | htop
  · refine ⟨C', hC', fun n q hq ↦ ?_⟩
    simp only [↓reduceIte]
    intro z
    have h := hstar n q hq
    simp only [↓reduceIte] at h
    refine (h z).trans (mul_le_mul_of_nonneg_left (ciSup_le fun j ↦ ?_) hC'.le)
    obtain ⟨k, hk⟩ := hsurj n j
    rw [← hk]
    exact le_ciSup (f := fun k ↦ ‖q.eval (Z'.pt n k : ℂ)‖) (finite_range _).bddAbove k
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
  obtain ⟨K, hK, hmain⟩ := theorem11_fin hP hC hC' (min_le_right ε₀ (1 / π)) Z Z' hsep
    (fun n q hq ↦ by
      have := hZ n q hq
      simp only [htop, ↓reduceIte] at this
      exact this.1)
    σ e (fun _ _ ↦ rfl) hsurj hnear
    (fun n q hq ↦ by
      have := hstar n q hq
      simp only [htop, ↓reduceIte] at this
      exact this.2)
  refine ⟨K, hK, fun n q hq ↦ ?_⟩
  simp only [htop, ↓reduceIte]
  exact hmain n q hq

end MZ
