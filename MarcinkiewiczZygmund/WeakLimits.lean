/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic

/-!
# Weak limits of separated sequences (M12)

Definition 16 in terms of points, and compactness.

## Implementation notes

In `exists_subseq_weaklyConverges` the truncated distance to `S k` is `min 1 (infEDist x (S k))`,
so that the empty set is at distance `1`. The limit is extracted at the rationals and then at every
real number by the Lipschitz bound.

-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {S : ℕ → Set ℝ} {Λ : Set ℝ} {δ : ℝ} {Z : TriangularFamily}

/-- Weak convergence in terms of points. -/
theorem weaklyConverges_iff :
    WeaklyConverges S Λ ↔ ∀ A ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (∀ x ∈ S k, |x| ≤ A → ∃ y ∈ Λ, |x - y| < ε) ∧
        ∀ y ∈ Λ, |y| ≤ A → ∃ x ∈ S k, |x - y| < ε := by
  constructor
  · intro h A ε hε
    set B := |A| + 1
    have hB0 : 0 < B := by positivity
    set ε' := min ε (1 / 2)
    have hε'0 : 0 < ε' := lt_min hε (by norm_num)
    filter_upwards [(h (-B) B (by linarith)).eventually_lt_const hε'0] with k hk
    have hfin : hausdorffEDist (Icc (-B) B ∩ S k ∪ {-B, B}) (Icc (-B) B ∩ Λ ∪ {-B, B}) ≠ ⊤ := by
      refine hausdorffEDist_ne_top_of_nonempty_of_bounded ?_ ?_ ?_ ?_
      · exact ⟨B, Or.inr (by simp)⟩
      · exact ⟨B, Or.inr (by simp)⟩
      · exact ((isBounded_Icc _ _).subset inter_subset_left).union (toFinite _).isBounded
      · exact ((isBounded_Icc _ _).subset inter_subset_left).union (toFinite _).isBounded
    have hmem : ∀ x : ℝ, |x| ≤ A → x ∈ Icc (-B) B := fun x hx ↦ by
      have := le_abs_self A
      exact abs_le.1 (by linarith)
    have far : ∀ x z : ℝ, |x| ≤ A → dist x z < ε' → z ∉ ({-B, B} : Set ℝ) := by
      intro x z hx hxz hz
      have h1 : |x - z| < 1 / 2 := lt_of_lt_of_le hxz (min_le_right _ _)
      have h2 : |z| = B := by
        rcases hz with rfl | rfl
        · rw [abs_neg, abs_of_pos hB0]
        · rw [abs_of_pos hB0]
      have h3 := abs_sub_abs_le_abs_sub z x
      rw [abs_sub_comm] at h3
      have := le_abs_self A
      linarith
    constructor
    · intro x hx hxA
      obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt
        (show x ∈ Icc (-B) B ∩ S k ∪ {-B, B} from Or.inl ⟨hmem x hxA, hx⟩) hk hfin
      rcases hy with hy | hy
      · exact ⟨y, hy.2, lt_of_lt_of_le hxy (min_le_left _ _)⟩
      · exact absurd hy (far x y hxA hxy)
    · intro y hy hyA
      obtain ⟨x, hx, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt'
        (show y ∈ Icc (-B) B ∩ Λ ∪ {-B, B} from Or.inl ⟨hmem y hyA, hy⟩) hk hfin
      rcases hx with hx | hx
      · exact ⟨x, hx.2, lt_of_lt_of_le hxy (min_le_left _ _)⟩
      · rw [dist_comm] at hxy
        exact absurd hx (far y x hyA hxy)
  · intro h a b _
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h (max |a| |b|) (ε / 2) (half_pos hε)] with k hk
    have habs : ∀ x ∈ Icc a b, |x| ≤ max |a| |b| := fun x hx ↦
      abs_le_max_abs_abs hx.1 hx.2
    have key : ∀ T U : Set ℝ,
        (∀ x ∈ T, |x| ≤ max |a| |b| → ∃ y ∈ U, |x - y| < ε / 2) →
        ∀ x ∈ Icc a b ∩ T ∪ {a, b}, ∃ y ∈ Icc a b ∩ U ∪ {a, b}, dist x y ≤ ε / 2 := by
      intro T U hTU x hx
      rcases hx with ⟨hxI, hxT⟩ | hx
      · obtain ⟨y, hyU, hxy⟩ := hTU x hxT (habs x hxI)
        rw [abs_lt] at hxy
        by_cases hya : y < a
        · refine ⟨a, Or.inr (by simp), ?_⟩
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [hxI.1]
        by_cases hyb : b < y
        · refine ⟨b, Or.inr (by simp), ?_⟩
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [hxI.2]
        refine ⟨y, Or.inl ⟨⟨not_lt.1 hya, not_lt.1 hyb⟩, hyU⟩, ?_⟩
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith
      · exact ⟨x, Or.inr hx, by rw [dist_self]; positivity⟩
    have hle : hausdorffDist (Icc a b ∩ S k ∪ {a, b}) (Icc a b ∩ Λ ∪ {a, b}) ≤ ε / 2 := by
      refine hausdorffDist_le_of_mem_dist (half_pos hε).le (key _ _ hk.1) (key _ _ ?_)
      intro y hy hyA
      obtain ⟨x, hx, hxy⟩ := hk.2 y hy hyA
      exact ⟨x, hx, by rwa [abs_sub_comm]⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg hausdorffDist_nonneg]
    linarith

/-- The weak limit of `δ`-separated sets is `δ`-separated. -/
theorem WeaklyConverges.separated (h : WeaklyConverges S Λ)
    (hS : ∀ᶠ k in atTop, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → δ ≤ |x - y|) :
    ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ |x - y| := by
  intro x hx y hy hxy
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
  set ε := min (η / 3) (|x - y| / 3)
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have h1 : ε ≤ η / 3 := min_le_left _ _
  have h2 : ε ≤ |x - y| / 3 := min_le_right _ _
  obtain ⟨k, hk, hkS⟩ :=
    ((weaklyConverges_iff.1 h (max |x| |y|) ε hε0).and hS).exists
  obtain ⟨x', hx', hxx⟩ := hk.2 x hx (le_max_left _ _)
  obtain ⟨y', hy', hyy⟩ := hk.2 y hy (le_max_right _ _)
  have t1 : |x - y| ≤ |x' - x| + |x' - y'| + |y' - y| := by
    have := abs_sub_le x x' y
    have := abs_sub_le x' y' y
    rw [abs_sub_comm x x'] at *
    linarith
  have t2 : |x' - y'| ≤ |x' - x| + |x - y| + |y' - y| := by
    have := abs_sub_le x' x y'
    have := abs_sub_le x y y'
    rw [abs_sub_comm y y'] at *
    linarith
  have hne : x' ≠ y' := by
    rintro rfl
    rw [sub_self, abs_zero] at t1
    linarith
  have := hkS x' hx' y' hy' hne
  linarith

/-- Every sequence of sets of real numbers has a weakly convergent subsequence. -/
theorem exists_subseq_weaklyConverges (S : ℕ → Set ℝ) :
    ∃ (ψ : ℕ → ℕ) (Λ : Set ℝ), StrictMono ψ ∧ IsClosed Λ ∧ WeaklyConverges (S ∘ ψ) Λ := by
  set d : ℕ → ℝ → ℝ := fun k x ↦ (min 1 (infEDist x (S k))).toReal with hd
  have htop : ∀ k x, min 1 (infEDist x (S k)) ≠ ⊤ := fun k x ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hd01 : ∀ k x, d k x ∈ Icc (0 : ℝ) 1 := fun k x ↦
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simp [ENNReal.ofReal_one])⟩
  have hlip : ∀ k x y, |d k x - d k y| ≤ |x - y| := by
    have h1 : ∀ k x y, d k x ≤ d k y + |x - y| := by
      intro k x y
      have h2 : min 1 (infEDist x (S k)) ≤ min 1 (infEDist y (S k)) + edist x y := by
        rw [← min_add_add_right]
        exact min_le_min le_self_add infEDist_le_infEDist_add_edist
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨htop k y, edist_ne_top _ _⟩) h2
      rwa [ENNReal.toReal_add (htop k y) (edist_ne_top _ _), ← dist_edist, Real.dist_eq] at h3
    intro k x y
    rw [abs_sub_le_iff]
    refine ⟨by linarith [h1 k x y], ?_⟩
    have := h1 k y x
    rw [abs_sub_comm] at this
    linarith
  obtain ⟨g, -, ψ, hψ, hg⟩ :=
    (isCompact_univ_pi fun _ : ℚ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      (x := fun k (q : ℚ) ↦ d k q) fun k q _ ↦ hd01 k q
  rw [tendsto_pi_nhds] at hg
  have hcau : ∀ x : ℝ, CauchySeq fun k ↦ d (ψ k) x := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt x (by positivity : 0 < ε / 3)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hg q).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have h1 := hN k hk l hl
    simp only [Function.comp_apply, Real.dist_eq] at h1 hq ⊢
    have h2 := hlip (ψ k) x q
    have h3 := hlip (ψ l) q x
    rw [abs_sub_comm (q : ℝ) x] at h3
    have h4 := abs_sub_le (d (ψ k) x) (d (ψ k) q) (d (ψ l) x)
    have h5 := abs_sub_le (d (ψ k) q) (d (ψ l) q) (d (ψ l) x)
    linarith
  choose D hD using fun x ↦ cauchySeq_tendsto_of_complete (hcau x)
  have hD0 : ∀ x, 0 ≤ D x := fun x ↦ ge_of_tendsto' (hD x) fun k ↦ (hd01 _ x).1
  have hDlip : ∀ x y, |D x - D y| ≤ |x - y| := fun x y ↦
    le_of_tendsto' ((hD x).sub (hD y)).abs fun k ↦ hlip _ x y
  have hDcont : Continuous D :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa [Real.dist_eq] using hDlip x y).continuous
  refine ⟨ψ, {x | D x = 0}, hψ, isClosed_eq hDcont continuous_const, ?_⟩
  rw [weaklyConverges_iff]
  intro A ε₀ hε₀
  set ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  refine Eventually.and ?_ ?_
  · by_contra hcon
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    have hbad' : ∀ k, ∃ x ∈ S (ψ (φ k)), |x| ≤ A ∧ ∀ y ∈ {x | D x = 0}, ε₀ ≤ |x - y| := by
      intro k
      have := hbad k
      push Not at this
      exact this
    choose x hxS hxA hxfar using hbad'
    obtain ⟨z, -, θ, hθ, hz⟩ :=
      (isCompact_Icc (a := -A) (b := A)).tendsto_subseq (x := x) fun k ↦ abs_le.1 (hxA k)
    have hdist : Tendsto (fun k ↦ |x (θ k) - z|) atTop (𝓝 0) := by
      have := (hz.sub_const z).abs
      rwa [sub_self, abs_zero] at this
    have hDz : D z ≤ 0 := by
      refine le_of_tendsto_of_tendsto' ((hD z).comp (hφ.comp hθ).tendsto_atTop) hdist fun k ↦ ?_
      have h0 : d (ψ (φ (θ k))) (x (θ k)) = 0 := by
        simp [hd, infEDist_zero_of_mem (hxS (θ k))]
      have h1 := hlip (ψ (φ (θ k))) z (x (θ k))
      rw [h0, sub_zero, abs_sub_comm z] at h1
      exact (le_abs_self _).trans h1
    obtain ⟨k, hk⟩ := (hdist.eventually_lt_const hε₀).exists
    exact (hxfar (θ k) z (le_antisymm hDz (hD0 z))).not_gt hk
  · obtain ⟨t, -, ht, hcover⟩ := finite_approx_of_totallyBounded
      (isCompact_Icc (a := -A) (b := A)).totallyBounded (ε / 4) (by positivity)
    have hev : ∀ᶠ k in atTop, ∀ c ∈ t, |d (ψ k) c - D c| < ε / 4 := by
      rw [eventually_all_finite ht]
      intro c _
      exact (Metric.tendsto_nhds.1 (hD c)) (ε / 4) (by positivity)
    filter_upwards [hev] with k hk
    intro y hy hyA
    obtain ⟨c, hct, hyc⟩ := mem_iUnion₂.1 (hcover (abs_le.1 hyA))
    rw [mem_ball, Real.dist_eq] at hyc
    have h1 := abs_lt.1 ((hlip (ψ k) y c).trans_lt hyc)
    have h2 := abs_lt.1 (hk c hct)
    have h3 := abs_lt.1 ((hDlip c y).trans_lt (by rwa [abs_sub_comm]))
    have h4 : d (ψ k) y < ε := by linarith [show D y = 0 from hy]
    have h5 : min 1 (infEDist y (S (ψ k))) < ENNReal.ofReal ε :=
      (ENNReal.lt_ofReal_iff_toReal_lt (htop _ _)).2 h4
    have h6 : infEDist y (S (ψ k)) < ENNReal.ofReal ε := by
      rcases min_lt_iff.1 h5 with h | h
      · exact absurd h (not_lt.2 (ENNReal.ofReal_le_one.2 hε1))
      · exact h
    obtain ⟨x, hx, hxy⟩ := infEDist_lt_iff.1 h6
    rw [edist_lt_ofReal, Real.dist_eq, abs_sub_comm] at hxy
    exact ⟨x, hx, hxy.trans_le hεle⟩

/-- The sequences `Λ(n)` of a separated family are uniformly separated. -/
theorem TriangularFamily.IsSeparated.exists_lift_separated (hZ : Z.IsSeparated) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ x ∈ Z.lift n, ∀ y ∈ Z.lift n, x ≠ y → δ ≤ |x - y| := by
  obtain ⟨ε, hε, hsep⟩ := hZ
  refine ⟨min 1 (ε / (2 * π)), lt_min one_pos (by positivity), fun n hn x hx y hy hxy ↦ ?_⟩
  obtain ⟨j, hj⟩ := hx
  obtain ⟨k, hk⟩ := hy
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rcases eq_or_ne j k with rfl | hjk
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hj.trans hk.symm)
    have hxm : x - y = m * n := by
      field_simp at hm
      linear_combination hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, zero_mul, sub_eq_zero] at hxm
      exact hxy hxm
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    refine (min_le_left _ _).trans ?_
    rw [hxm, abs_mul, Nat.abs_cast]
    nlinarith
  · have h1 := hsep n j k hjk
    rw [← hj, ← hk] at h1
    have h2 := h1.trans (norm_circleExp_sub_le _ _)
    have h3 : 2 * π * x / n - 2 * π * y / n = 2 * π * (x - y) / n := by ring
    rw [h3, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, Nat.abs_cast,
      div_le_div_iff_of_pos_right hn0] at h2
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ Real.two_pi_pos]
    linarith

end MZ
