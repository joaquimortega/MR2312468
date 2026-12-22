/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.HilbertLemmas
public import MarcinkiewiczZygmund.Localization

/-!
# The necessary density condition (M11)

Comparison of dimensions (Ramanathan and Steger) for `p = 2`.

The generation `n` is compared with the orthonormal system of the normalized reproducing kernels at
the roots of unity of order `d + 1`, `d = ⌊κ n⌋`, in the space of the coefficients of the
polynomials of degree at most `d`: a dual frame of the kernels at the points of `𝒵(n)` localizes,
and `card_mul_le_of_forall_orthogonal` gives the count.

## Implementation notes

* The roots of unity have order `d + 1`, the dimension of the space (the paper takes order `n` in
  the space of dimension `n + 1`); only then are the kernels orthogonal.
* The lattice points are counted in a half-open interval, so that no two of them are congruent.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal InnerProductSpace Real Topology

namespace MZ

variable {Z : TriangularFamily}

/-- A lower bound for the lower density: it is enough to count up to a constant `B`. -/
theorem TriangularFamily.ofReal_le_lowerDensity (Z : TriangularFamily) {a B R₀ : ℝ}
    (h : ∀ R : ℝ, R₀ ≤ R → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, a * R - B ≤ Z.arcCount n x (R / n)) :
    ENNReal.ofReal a ≤ Z.lowerDensity := by
  have h1 : Tendsto (fun R : ℝ ↦ ENNReal.ofReal ((a * R - B) / R)) atTop
      (𝓝 (ENNReal.ofReal a)) := by
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun R : ℝ ↦ a - B * R⁻¹) atTop (𝓝 (a - B * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul B)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    field_simp
  rw [← h1.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop R₀, eventually_gt_atTop 0] with R hR hR0
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h R hR] with n hn
  rw [ENNReal.ofReal_div_of_pos hR0]
  gcongr
  refine le_iInf₂ fun x _ ↦ ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hn x)

/-! ## The Hilbert space of coefficients -/

/-- The polynomial with coefficients `g`. -/
private def coeffPoly {d : ℕ} (g : EuclideanSpace ℂ (Fin (d + 1))) : ℂ[X] :=
  ∑ k : Fin (d + 1), C (g k) * X ^ (k : ℕ)

/-- The reproducing kernel at the point `w` of the circle. -/
private def kernelVec (d : ℕ) (w : Circle) : EuclideanSpace ℂ (Fin (d + 1)) :=
  WithLp.toLp 2 fun k ↦ (starRingEnd ℂ) (w : ℂ) ^ (k : ℕ)

private theorem natDegree_coeffPoly_le {d : ℕ} (g : EuclideanSpace ℂ (Fin (d + 1))) :
    (coeffPoly g).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun k _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.isLt)

private theorem eval_coeffPoly {d : ℕ} (g : EuclideanSpace ℂ (Fin (d + 1))) (z : ℂ) :
    (coeffPoly g).eval z = ∑ k : Fin (d + 1), g k * z ^ (k : ℕ) := by
  simp [coeffPoly, eval_finsetSum]

private theorem inner_kernelVec {d : ℕ} (w : Circle) (g : EuclideanSpace ℂ (Fin (d + 1))) :
    ⟪kernelVec d w, g⟫_ℂ = (coeffPoly g).eval (w : ℂ) := by
  simp [eval_coeffPoly, kernelVec, PiLp.inner_apply]

/-- Parseval's identity for the polynomials. -/
private theorem circlePow_two_coeffPoly {d : ℕ} (g : EuclideanSpace ℂ (Fin (d + 1))) :
    circlePow 2 ((coeffPoly g).eval ·) = 2 * π * ‖g‖ ^ 2 := by
  have hpt : ∀ θ : ℝ, ((‖(coeffPoly g).eval (Circle.exp θ : ℂ)‖ ^ (2 : ℝ) : ℝ) : ℂ) =
      ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
        g k * (starRingEnd ℂ) (g l) * (Circle.exp θ : ℂ) ^ ((k : ℤ) - l) := by
    intro θ
    rw [Real.rpow_two, Complex.ofReal_pow, ← Complex.mul_conj', eval_coeffPoly, map_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
      zpow_sub₀ (Circle.coe_ne_zero _), zpow_natCast, zpow_natCast, inv_pow]
    ring
  have hcont : ∀ m : ℤ, Continuous fun θ : ℝ ↦ (Circle.exp θ : ℂ) ^ m := fun m ↦
    (continuous_subtypeVal.comp Circle.exp.continuous).zpow₀ m
      fun θ ↦ Or.inl (Circle.coe_ne_zero _)
  apply Complex.ofReal_injective
  rw [circlePow, ← intervalIntegral.integral_ofReal]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (continuous_finsetSum _ fun l _ ↦ (hcont _).const_mul _).intervalIntegrable _ _]
  have hk : ∀ k : Fin (d + 1), (∫ θ in (0 : ℝ)..2 * π, ∑ l : Fin (d + 1),
      g k * (starRingEnd ℂ) (g l) * (Circle.exp θ : ℂ) ^ ((k : ℤ) - l)) =
      (2 * π : ℂ) * (‖g k‖ : ℂ) ^ 2 := by
    intro k
    rw [intervalIntegral.integral_finsetSum fun l _ ↦
      ((hcont _).const_mul _).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul, integral_circleExp_zpow, sub_eq_zero,
      Nat.cast_inj, Fin.val_inj]
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl, Complex.mul_conj']
      push_cast
      ring
    · intro l _ hl
      rw [ite_eq_right hl.symm, Complex.ofReal_zero, mul_zero]
    · simp
  simp_rw [hk]
  rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  push_cast
  rfl

private theorem inner_kernelVec_kernelVec (d : ℕ) (v w : Circle) :
    ⟪kernelVec d v, kernelVec d w⟫_ℂ =
      ∑ k ∈ Finset.range (d + 1), ((v : ℂ) * (starRingEnd ℂ) (w : ℂ)) ^ k := by
  rw [inner_kernelVec, eval_coeffPoly, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, mul_comm]
  rfl

/-- The roots of unity of order `d + 1`. -/
private def lattice (d l : ℕ) : Circle := Circle.exp (2 * π * l / (d + 1))

private theorem orthonormal_lattice (d : ℕ) :
    Orthonormal ℂ fun l : Fin (d + 1) ↦
      (((√(d + 1))⁻¹ : ℝ) : ℂ) • kernelVec d (lattice d l) := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hsq : (√(d + 1 : ℝ))⁻¹ * (√(d + 1))⁻¹ = (d + 1 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd.le]
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / (d + 1 : ℕ)) with hζ
  have hprim : IsPrimitiveRoot ζ (d + 1) := Complex.isPrimitiveRoot_exp _ d.succ_ne_zero
  have hlat : ∀ l : ℕ, (lattice d l : ℂ) = ζ ^ l := by
    intro l
    rw [lattice, Circle.coe_exp, hζ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [orthonormal_iff_ite]
  intro l m
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    hsq, inner_kernelVec_kernelVec]
  set r : ℂ := (lattice d l : ℂ) * (starRingEnd ℂ) (lattice d m : ℂ) with hr
  have hr' : r = (lattice d l : ℂ) / lattice d m := by
    rw [hr, ← Circle.coe_inv_eq_conj, Circle.coe_inv, div_eq_mul_inv]
  split_ifs with h
  · subst h
    have : r = 1 := by rw [hr', div_self (Circle.coe_ne_zero _)]
    simp only [this, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast d.succ_ne_zero)
  · have h1 : r ≠ 1 := by
      rw [hr', Ne, div_eq_one_iff_eq (Circle.coe_ne_zero _), hlat, hlat]
      exact fun he ↦ h (Fin.ext (hprim.pow_inj l.isLt m.isLt he))
    have h2 : r ^ (d + 1) = 1 := by
      have : ∀ l : ℕ, (ζ ^ l) ^ (d + 1) = 1 := fun l ↦ by
        rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      rw [hr', div_pow, hlat, hlat, this, this, div_one]
    rw [geom_sum_eq h1, h2, sub_self, zero_div, mul_zero]

/-- The kernel is small away from the diagonal. -/
private theorem norm_inner_kernelVec_le (d : ℕ) (w : Circle) {θ : ℝ} (hθ : |θ| ≤ π)
    (hθ0 : θ ≠ 0) :
    ‖⟪kernelVec d (w * Circle.exp θ), kernelVec d w⟫_ℂ‖ ≤ π / |θ| := by
  have hr : ((w * Circle.exp θ : Circle) : ℂ) * (starRingEnd ℂ) (w : ℂ) = Circle.exp θ := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_right_comm, mul_inv_cancel, one_mul]
  rw [inner_kernelVec_kernelVec, hr]
  have hlow := abs_le_norm_circleExp_sub_one hθ
  have hpos : 0 < 2 / π * |θ| := mul_pos (by positivity) (abs_pos.2 hθ0)
  have h1 : (Circle.exp θ : ℂ) ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hlow
    linarith
  rw [geom_sum_eq h1, norm_div]
  have hnum : ‖(Circle.exp θ : ℂ) ^ (d + 1) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, Circle.norm_coe, one_pow, norm_one]
    norm_num
  refine (div_le_div₀ zero_le_two hnum hpos hlow).trans_eq ?_
  field_simp

/-! ## The dual frame -/

private theorem exists_dualFrame {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι] {k : ι → H} {c : ℝ} (hc : 0 < c)
    (h : ∀ g : H, c * ‖g‖ ^ 2 ≤ ∑ i, ‖⟪k i, g⟫_ℂ‖ ^ 2) :
    ∃ e : ι → H, (∀ x : H, x = ∑ i, ⟪k i, x⟫_ℂ • e i) ∧
      ∀ g : H, ∑ i, ‖⟪e i, g⟫_ℂ‖ ^ 2 ≤ c⁻¹ * ‖g‖ ^ 2 := by
  let T : H →ₗ[ℂ] H := ∑ i, (innerₛₗ ℂ (k i)).smulRight (k i)
  have hT : ∀ g, T g = ∑ i, ⟪k i, g⟫_ℂ • k i := fun g ↦ by
    simp [T]
  have hsymm : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
    intro x y
    rw [hT, hT, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  have hquad : ∀ g, ⟪g, T g⟫_ℂ = ((∑ i, ‖⟪k i, g⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    rw [hT, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm g, Complex.mul_conj', Complex.ofReal_pow]
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h0 := hquad g
    rw [hg, inner_zero_right, eq_comm, Complex.ofReal_eq_zero] at h0
    have h1 := h g
    rw [h0] at h1
    have h2 : ‖g‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
  let E := LinearEquiv.ofInjectiveEndo T hinj
  have hE : ∀ y, T (E.symm y) = y := fun y ↦ E.apply_symm_apply y
  have hsymm' : ∀ x y, ⟪E.symm x, y⟫_ℂ = ⟪x, E.symm y⟫_ℂ := by
    intro x y
    conv_lhs => rw [← hE y]
    rw [← hsymm, hE]
  refine ⟨fun i ↦ E.symm (k i), fun x ↦ ?_, fun g ↦ ?_⟩
  · have : E.symm (T x) = x := E.symm_apply_apply x
    conv_lhs => rw [← this, hT]
    simp only [map_sum, map_smul]
  · set u := E.symm g with hu
    have hsum : ∑ i, ‖⟪E.symm (k i), g⟫_ℂ‖ ^ 2 = ∑ i, ‖⟪k i, u⟫_ℂ‖ ^ 2 := by
      simp_rw [hsymm', ← hu]
    rw [hsum]
    have hle : ∑ i, ‖⟪k i, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ * ‖g‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) u (T u)
      rwa [hquad, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hu, hE,
        ← hu] at this
    have hu' : c * ‖u‖ ≤ ‖g‖ := by
      rcases (norm_nonneg u).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact norm_nonneg _
      · refine le_of_mul_le_mul_right ?_ h0
        calc c * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2 := by ring
          _ ≤ ‖g‖ * ‖u‖ := by rw [mul_comm ‖g‖]; exact (h u).trans hle
    refine hle.trans ?_
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    calc ‖u‖ * ‖g‖ * c = (c * ‖u‖) * ‖g‖ := by ring
      _ ≤ ‖g‖ * ‖g‖ := by gcongr
      _ = ‖g‖ ^ 2 := (sq _).symm

/-! ## The tail sum -/

private theorem sum_range_inv_sq_le {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (N : ℕ) :
    ∑ i ∈ Finset.range N, ((ρ + i * δ) ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ + (ρ * δ)⁻¹ := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), ((ρ + i * δ) ^ 2)⁻¹ ≤
      (ρ ^ 2)⁻¹ + δ⁻¹ * (ρ⁻¹ - (ρ + N * δ)⁻¹) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have ha : 0 < ρ + N * δ := by positivity
      have hb : 0 < ρ + (N + 1 : ℕ) * δ := by positivity
      have hstep : ((ρ + (N + 1 : ℕ) * δ) ^ 2)⁻¹ ≤
          δ⁻¹ * ((ρ + N * δ)⁻¹ - (ρ + (N + 1 : ℕ) * δ)⁻¹) := by
        have h1 : δ⁻¹ * ((ρ + N * δ)⁻¹ - (ρ + (N + 1 : ℕ) * δ)⁻¹) =
            ((ρ + N * δ) * (ρ + (N + 1 : ℕ) * δ))⁻¹ := by
          rw [inv_sub_inv ha.ne' hb.ne']
          have : ρ + (N + 1 : ℕ) * δ - (ρ + N * δ) = δ := by push_cast; ring
          rw [this]
          field_simp
        rw [h1, sq]
        gcongr
        exact Nat.le_succ N
      rw [mul_sub] at ih hstep ⊢
      linarith
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ N =>
    refine (key N).trans ?_
    have : 0 ≤ δ⁻¹ * (ρ + N * δ)⁻¹ := by positivity
    rw [mul_sub, mul_inv, mul_comm ρ⁻¹]
    linarith

private theorem sum_inv_sq_le_of_nonneg {ι : Type*} {s : Finset ι} {θ : ι → ℝ} {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (h1 : ∀ j ∈ s, ρ ≤ θ j)
    (h2 : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ ≤ |θ j - θ k|) :
    ∑ j ∈ s, (θ j ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ + (ρ * δ)⁻¹ := by
  classical
  set f : ι → ℕ := fun j ↦ ⌊(θ j - ρ) / δ⌋₊ with hf
  have hlow : ∀ j ∈ s, ρ + f j * δ ≤ θ j := by
    intro j hj
    have := Nat.floor_le (div_nonneg (sub_nonneg.2 (h1 j hj)) hδ.le)
    rw [le_div_iff₀ hδ] at this
    simp only [hf]
    linarith
  have hhigh : ∀ j, θ j < ρ + (f j + 1) * δ := by
    intro j
    have := Nat.lt_floor_add_one ((θ j - ρ) / δ)
    rw [div_lt_iff₀ hδ] at this
    simp only [hf]
    linarith
  have hinj : Set.InjOn f s := by
    intro j hj k hk hjk
    by_contra hne
    have := h2 j hj k hk hne
    have a := hlow j hj
    have b := hlow k hk
    have c := hhigh j
    have d := hhigh k
    rw [hjk] at a c
    have : |θ j - θ k| < δ := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    linarith
  calc ∑ j ∈ s, (θ j ^ 2)⁻¹ ≤ ∑ j ∈ s, ((ρ + f j * δ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        gcongr
        exact hlow j hj
    _ = ∑ i ∈ s.image f, ((ρ + i * δ) ^ 2)⁻¹ :=
        (Finset.sum_image (f := fun i : ℕ ↦ ((ρ + i * δ) ^ 2)⁻¹) hinj).symm
    _ ≤ ∑ i ∈ Finset.range ((s.image f).sup id + 1), ((ρ + i * δ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ by positivity
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    _ ≤ _ := sum_range_inv_sq_le hρ hδ _

private theorem sum_inv_sq_le {ι : Type*} {s : Finset ι} {θ : ι → ℝ} {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (h1 : ∀ j ∈ s, ρ ≤ |θ j|)
    (h2 : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ ≤ |θ j - θ k|) :
    ∑ j ∈ s, (θ j ^ 2)⁻¹ ≤ 2 * ((ρ ^ 2)⁻¹ + (ρ * δ)⁻¹) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j ↦ 0 ≤ θ j), two_mul]
  refine add_le_add (sum_inv_sq_le_of_nonneg hρ hδ (fun j hj ↦ ?_) fun j hj k hk ↦ ?_) ?_
  · rw [Finset.mem_filter] at hj
    simpa [abs_of_nonneg hj.2] using h1 j hj.1
  · exact h2 j (Finset.mem_filter.1 hj).1 k (Finset.mem_filter.1 hk).1
  · have := sum_inv_sq_le_of_nonneg (s := s.filter fun j ↦ ¬0 ≤ θ j) (θ := fun j ↦ -θ j) hρ hδ
      (fun j hj ↦ by
        rw [Finset.mem_filter, not_le] at hj
        simpa [abs_of_neg hj.2] using h1 j hj.1)
      (fun j hj k hk hne ↦ by
        rw [neg_sub_neg, abs_sub_comm]
        exact h2 j (Finset.mem_filter.1 hj).1 k (Finset.mem_filter.1 hk).1 hne)
    simpa only [neg_sq] using this

/-! ## Localization and counting -/

/-- A vector orthogonal to the dual vectors of the points in the arc is small at the points well
inside the arc. -/
private theorem norm_sq_eval_le_of_orthogonal {d M : ℕ} {z : Fin (M + 1) → Circle}
    {e : Fin (M + 1) → EuclideanSpace ℂ (Fin (d + 1))} {c : ℝ} (hc : 0 < c)
    (hrec : ∀ x, x = ∑ j, ⟪kernelVec d (z j), x⟫_ℂ • e j)
    (hbd : ∀ g, ∑ j, ‖⟪e j, g⟫_ℂ‖ ^ 2 ≤ c⁻¹ * ‖g‖ ^ 2)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hsep : ∀ j k, j ≠ k → δ ≤ ‖(z j : ℂ) - z k‖)
    {x L t : ℝ} (ht : t ∈ Icc (x + ρ) (x + L - ρ)) {S : Finset (Fin (M + 1))}
    (hS : ∀ j, (∃ s ∈ Ioo x (x + L), Circle.exp s = z j) → j ∈ S)
    {g : EuclideanSpace ℂ (Fin (d + 1))} (hg : ‖g‖ ≤ 1) (horth : ∀ j ∈ S, ⟪e j, g⟫_ℂ = 0) :
    ‖⟪kernelVec d (Circle.exp t), g⟫_ℂ‖ ^ 2 ≤
      π ^ 2 * (2 * ((ρ ^ 2)⁻¹ + (ρ * δ)⁻¹)) * c⁻¹ := by
  classical
  set w := Circle.exp t with hw
  choose θ hθπ hθ using fun j ↦ exists_eq_mul_circleExp (z j) w
  have hfar : ∀ j ∈ Sᶜ, ρ ≤ |θ j| := by
    intro j hj
    rw [Finset.mem_compl] at hj
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    refine hj (hS j ⟨t + θ j, ⟨?_, ?_⟩, ?_⟩)
    · linarith [ht.1]
    · linarith [ht.2]
    · rw [Circle.exp_add, ← hw, ← hθ]
  have hdist : ∀ j k, j ≠ k → δ ≤ |θ j - θ k| := by
    intro j k hjk
    refine (hsep j k hjk).trans ?_
    rw [hθ j, hθ k, Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe,
      one_mul]
    exact norm_circleExp_sub_le _ _
  have hexp : ⟪kernelVec d w, g⟫_ℂ =
      ∑ j ∈ Sᶜ, (starRingEnd ℂ) ⟪kernelVec d (z j), kernelVec d w⟫_ℂ * ⟪e j, g⟫_ℂ := by
    conv_lhs => rw [hrec (kernelVec d w)]
    rw [sum_inner]
    simp_rw [inner_smul_left]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    rw [Finset.mem_compl, not_not] at hj
    rw [horth j hj, mul_zero]
  have hcs : ‖⟪kernelVec d w, g⟫_ℂ‖ ^ 2 ≤
      (∑ j ∈ Sᶜ, ‖⟪kernelVec d (z j), kernelVec d w⟫_ℂ‖ ^ 2) * ∑ j ∈ Sᶜ, ‖⟪e j, g⟫_ℂ‖ ^ 2 := by
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    gcongr
    rw [hexp]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [norm_mul, RCLike.norm_conj]
  have hA : ∑ j ∈ Sᶜ, ‖⟪kernelVec d (z j), kernelVec d w⟫_ℂ‖ ^ 2 ≤
      π ^ 2 * (2 * ((ρ ^ 2)⁻¹ + (ρ * δ)⁻¹)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_inv_sq_le (s := Sᶜ) (θ := θ) hρ hδ hfar fun j _ k _ h ↦ hdist j k h) (sq_nonneg π))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have h0 : θ j ≠ 0 := abs_pos.1 (hρ.trans_le (hfar j hj))
    have := norm_inner_kernelVec_le d w (hθπ j) h0
    rw [← hθ j] at this
    refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq ?_
    rw [div_pow, sq_abs, div_eq_mul_inv]
  have hB : ∑ j ∈ Sᶜ, ‖⟪e j, g⟫_ℂ‖ ^ 2 ≤ c⁻¹ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ sq_nonneg _).trans ((hbd g).trans ?_)
    exact mul_le_of_le_one_right (inv_nonneg.2 hc.le) (pow_le_one₀ (norm_nonneg _) hg)
  exact hcs.trans (mul_le_mul hA hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))

/-- The number of roots of unity of order `d + 1` in an arc. -/
private theorem exists_lattice_finset (d : ℕ) (a : ℝ) {l : ℝ} (hl : l ≤ 2 * π) :
    ∃ J : Finset (Fin (d + 1)), (d + 1) * l / (2 * π) - 1 ≤ (J.card : ℝ) ∧
      ∀ i ∈ J, ∃ t ∈ Icc a (a + l), Circle.exp t = lattice d i := by
  classical
  refine ⟨Finset.univ.filter fun i : Fin (d + 1) ↦
    ∃ t ∈ Icc a (a + l), Circle.exp t = lattice d i, ?_, fun i hi ↦ (Finset.mem_filter.1 hi).2⟩
  set h : ℝ := 2 * π / (d + 1) with hh
  have h0 : 0 < h := by positivity
  set I := Finset.Ico ⌈a / h⌉ ⌈(a + l) / h⌉ with hI
  have hmem : ∀ m ∈ I, h * m ∈ Ico a (a + l) := by
    intro m hm
    rw [hI, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil, div_le_iff₀ h0, lt_div_iff₀ h0] at hm
    rw [mul_comm]
    exact hm
  have hd : (0 : ℤ) < (d : ℤ) + 1 := by positivity
  let f : ℤ → Fin (d + 1) := fun m ↦ ⟨(m % ((d : ℤ) + 1)).toNat, by
    have h1 := Int.emod_nonneg m hd.ne'
    have h2 := Int.emod_lt_of_pos m hd
    omega⟩
  have hf : ∀ m, ((f m : ℕ) : ℤ) = m % ((d : ℤ) + 1) := fun m ↦
    Int.toNat_of_nonneg (Int.emod_nonneg m hd.ne')
  have hmaps : ∀ m ∈ I, f m ∈ Finset.univ.filter fun i : Fin (d + 1) ↦
      ∃ t ∈ Icc a (a + l), Circle.exp t = lattice d i := by
    intro m hm
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, h * m, Ico_subset_Icc_self (hmem m hm), ?_⟩
    rw [lattice, Circle.exp_eq_exp]
    refine ⟨m / ((d : ℤ) + 1), ?_⟩
    have h1 : (m : ℝ) = ((f m : ℕ) : ℝ) + ((d : ℝ) + 1) * (m / ((d : ℤ) + 1) : ℤ) := by
      have := Int.emod_add_mul_ediv m ((d : ℤ) + 1)
      rw [← hf] at this
      exact_mod_cast this.symm
    conv_lhs => rw [h1]
    rw [hh]
    field_simp
  have hinj : Set.InjOn f I := by
    intro m hm m' hm' he
    have h1 : m % ((d : ℤ) + 1) = m' % ((d : ℤ) + 1) := by rw [← hf, ← hf, he]
    have h2 : |m' - m| < (d : ℤ) + 1 := by
      have a1 := hmem m hm
      have a2 := hmem m' hm'
      have h3 : h * ((d : ℝ) + 1) = 2 * π := by rw [hh]; field_simp
      have h4 : |h * (m' : ℝ) - h * m| < h * ((d : ℝ) + 1) := by
        rw [h3, abs_sub_lt_iff]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      rw [← mul_sub, abs_mul, abs_of_pos h0] at h4
      exact_mod_cast lt_of_mul_lt_mul_left h4 h0.le
    have h5 := Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd h1) h2
    omega
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  refine le_trans ?_ (Nat.cast_le.2 hcard)
  have h1 : ((⌈(a + l) / h⌉ - ⌈a / h⌉ : ℤ) : ℝ) ≤ (I.card : ℝ) := by
    rw [hI, Int.card_Ico]
    exact_mod_cast Int.self_le_toNat _
  refine le_trans ?_ h1
  have h2 := Int.le_ceil ((a + l) / h)
  have h3 := Int.ceil_lt_add_one (a / h)
  have h4 : (d + 1) * l / (2 * π) = (a + l) / h - a / h := by
    rw [hh]
    field_simp
    ring
  push_cast
  linarith

/-- The count in an arc of length `L ≤ 2π` for the generation `n`. -/
private theorem le_arcCount_of_revIneq {n d : ℕ} {κ C ε₀ ε r x L : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (h : RevIneq Z 2 κ C) (hn : 1 ≤ n) (hdle : (d : ℝ) ≤ κ * n) (hdge : κ * n ≤ d + 1)
    (hε₀ : 0 < ε₀)
    (hsep : ∀ j k, j ≠ k → ε₀ / n ≤ ‖(Z.pt n j : ℂ) - Z.pt n k‖)
    (hr : 0 < r) (hsmall : π * C / κ * ((r ^ 2)⁻¹ + (r * ε₀)⁻¹) ≤ ε ^ 2) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hL : L ≤ 2 * π) :
    (1 - ε ^ 2) * ((d + 1) * (L - 2 * r / n) / (2 * π) - 1) ≤ Z.arcCount n x L := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := 2 * π * (n + 1) / C with hcdef
  have hc : 0 < c := by positivity
  have hframe : ∀ g : EuclideanSpace ℂ (Fin (d + 1)),
      c * ‖g‖ ^ 2 ≤ ∑ j, ‖⟪kernelVec d (Z.pt n j), g⟫_ℂ‖ ^ 2 := by
    intro g
    have hdeg : ((coeffPoly g).natDegree : ℝ) ≤ κ * n :=
      le_trans (by exact_mod_cast natDegree_coeffPoly_le g) hdle
    have := h n (coeffPoly g) hdeg
    rw [ite_eq_right (by simp), ENNReal.toReal_ofNat, circlePow_two_coeffPoly] at this
    simp_rw [inner_kernelVec, ← Real.rpow_two]
    rw [Real.rpow_two ‖g‖, hcdef, div_mul_eq_mul_div, div_le_iff₀ hC]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    linear_combination this
  obtain ⟨e, hrec, hbd⟩ := exists_dualFrame hc hframe
  have hl : L - 2 * r / n ≤ 2 * π := by
    have : 0 ≤ 2 * r / n := by positivity
    linarith
  obtain ⟨J, hJ, hJmem⟩ := exists_lattice_finset d (x + r / n) hl
  set S := Finset.univ.filter fun j ↦ ∃ s ∈ Ioo x (x + L), Circle.exp s = Z.pt n j with hSdef
  have hcount : (Z.arcCount n x L : ℝ) = S.card := by
    rw [TriangularFamily.arcCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have horth : ∀ i ∈ J, ∀ g : EuclideanSpace ℂ (Fin (d + 1)), ‖g‖ ≤ 1 →
      (∀ j ∈ S, ⟪e j, g⟫_ℂ = 0) →
      ‖⟪(((√(d + 1))⁻¹ : ℝ) : ℂ) • kernelVec d (lattice d i), g⟫_ℂ‖ ≤ ε := by
    intro i hi g hg hgS
    obtain ⟨t, ht, hti⟩ := hJmem i hi
    have ht' : t ∈ Icc (x + r / n) (x + L - r / n) := by
      have : x + r / n + (L - 2 * r / n) = x + L - r / n := by ring
      rwa [this] at ht
    have hloc := norm_sq_eval_le_of_orthogonal hc hrec hbd (div_pos hε₀ hn0) (div_pos hr hn0)
      hsep ht' (S := S) (fun j hj ↦ by simpa [hSdef] using hj) hg hgS
    rw [hti] at hloc
    refine (sq_le_sq₀ (norm_nonneg _) hε).1 (le_trans ?_ hsmall)
    have hd1 : (0 : ℝ) < d + 1 := by positivity
    rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_of_nonneg (by positivity),
      mul_pow, inv_pow, Real.sq_sqrt hd1.le, inv_mul_le_iff₀ hd1]
    refine hloc.trans ?_
    set A := (r ^ 2)⁻¹ + (r * ε₀)⁻¹ with hA
    have : 0 ≤ A := by positivity
    have e1 : ((r / n) ^ 2)⁻¹ + (r / n * (ε₀ / n))⁻¹ = (n : ℝ) ^ 2 * A := by
      rw [hA]
      field_simp
    rw [e1, hcdef, inv_div]
    have e2 : π ^ 2 * (2 * ((n : ℝ) ^ 2 * A)) * (C / (2 * π * (n + 1))) =
        π * C * A * ((n : ℝ) ^ 2 / (n + 1)) := by
      field_simp
    have e3 : (d + 1 : ℝ) * (π * C / κ * A) = π * C * A * ((d + 1) / κ) := by ring
    rw [e2, e3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (n : ℝ) ^ 2 / (n + 1) ≤ n := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    refine h1.trans ?_
    rw [le_div_iff₀ hκ, mul_comm]
    exact hdge
  have hcmp := card_mul_le_of_forall_orthogonal (orthonormal_lattice d) (S := S) (J := J)
    (k := e) horth
  rw [hcount]
  refine le_trans ?_ hcmp
  rw [mul_comm (J.card : ℝ)]
  exact mul_le_mul_of_nonneg_left hJ (sub_nonneg.2 (pow_le_one₀ hε hε1))

/-- If the second inequality holds in `L²` for the degrees at most `κ n`, then
`D⁻(𝒵) ≥ κ / 2π`. -/
theorem le_lowerDensity_of_revIneq (hZ : Z.IsSeparated) {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (h : RevIneq Z 2 κ C) : ENNReal.ofReal (κ / (2 * π)) ≤ Z.lowerDensity := by
  obtain ⟨ε₀, hε₀, hsep⟩ := hZ
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal ((1 - ε ^ 2) * (κ / (2 * π))) ≤ Z.lowerDensity := by
    intro ε hε hε1
    have hlim : Tendsto (fun r : ℝ ↦ π * C / κ * ((r ^ 2)⁻¹ + (r * ε₀)⁻¹)) atTop
        (𝓝 (π * C / κ * (0 + 0))) := by
      refine (Tendsto.add ?_ ?_).const_mul _
      · exact (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
      · exact (tendsto_id.atTop_mul_const hε₀).inv_tendsto_atTop
    rw [add_zero, mul_zero] at hlim
    obtain ⟨r, hsmall, hr⟩ := ((hlim.eventually_le_const (pow_pos hε 2)).and
      (eventually_gt_atTop 0)).exists
    have h1ε : 0 ≤ 1 - ε ^ 2 := sub_nonneg.2 (pow_le_one₀ hε.le hε1.le)
    refine Z.ofReal_le_lowerDensity (B := (1 - ε ^ 2) * (κ * r / π + 1)) (R₀ := 2 * r)
      fun R hR ↦ ?_
    have : 0 ≤ R := le_trans (by positivity) hR
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (R / (2 * π))] with n hn hnR x
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : R / n ≤ 2 * π := by
      rw [div_le_iff₀ Real.two_pi_pos] at hnR
      rw [div_le_iff₀ hn0]
      linarith
    have hdge : κ * n ≤ (⌊κ * n⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hcount := le_arcCount_of_revIneq (d := ⌊κ * n⌋₊) (x := x) hκ hC h hn
      (Nat.floor_le (by positivity)) hdge hε₀ (hsep n) hr hsmall hε.le hε1.le hL
    refine le_trans ?_ hcount
    have h2 : κ * (R - 2 * r) / (2 * π) ≤
        ((⌊κ * n⌋₊ : ℝ) + 1) * (R / n - 2 * r / n) / (2 * π) := by
      gcongr ?_ / _
      have h3 : κ * (R - 2 * r) = κ * n * (R / n - 2 * r / n) := by field_simp
      rw [h3]
      refine mul_le_mul_of_nonneg_right hdge ?_
      rw [div_sub_div_same]
      exact div_nonneg (sub_nonneg.2 hR) hn0.le
    have h4 : (1 - ε ^ 2) * (κ / (2 * π)) * R - (1 - ε ^ 2) * (κ * r / π + 1) =
        (1 - ε ^ 2) * (κ * (R - 2 * r) / (2 * π) - 1) := by
      field_simp
      ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right h2 1) h1ε
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 - ε ^ 2) * (κ / (2 * π)))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (κ / (2 * π)))) := by
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have : Continuous fun ε : ℝ ↦ (1 - ε ^ 2) * (κ / (2 * π)) := by fun_prop
    simpa using this.tendsto 0
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact key ε hε.1 hε.2

end MZ
