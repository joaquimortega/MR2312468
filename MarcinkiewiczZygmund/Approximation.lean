/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Basic

/-!
# Approximation of continuous functions by trigonometric polynomials (M09)

Proposition 3.

## Implementation notes

* The proof is that of the paper: Weierstrass' theorem (`exists_isTrigPoly_norm_sub_le`) and the
  inequality of the family for `p = ∞`. A trigonometric polynomial of degree `n` has on the circle
  the modulus of a polynomial of degree `2n`, hence the generation `2n`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {Z : TriangularFamily}

/-- A trigonometric polynomial of degree at most `N` has degree at most `n` for `N ≤ n`. -/
private lemma IsTrigPoly.mono {N n : ℕ} {u : Circle → ℂ} (h : IsTrigPoly N u) (hn : N ≤ n) :
    IsTrigPoly n u := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun k ↦ if k ∈ Finset.Icc (-(N : ℤ)) N then c k else 0, fun z ↦ ?_⟩
  have hs : Finset.Icc (-(N : ℤ)) N ⊆ Finset.Icc (-(n : ℤ)) n :=
    Finset.Icc_subset_Icc (by lia) (by lia)
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hs, hc z]

/-- A difference of trigonometric polynomials of degree at most `n` is one. -/
private lemma IsTrigPoly.sub {n : ℕ} {u v : Circle → ℂ} (hu : IsTrigPoly n u)
    (hv : IsTrigPoly n v) : IsTrigPoly n (fun z ↦ u z - v z) := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨d, hd⟩ := hv
  refine ⟨fun k ↦ c k - d k, fun z ↦ ?_⟩
  simp only [sub_mul, Finset.sum_sub_distrib, hc z, hd z]

/-- On the circle, the modulus of a trigonometric polynomial of degree at most `n` is that of a
polynomial of degree at most `2 * n`. -/
private lemma IsTrigPoly.exists_polynomial {n : ℕ} {u : Circle → ℂ} (hu : IsTrigPoly n u) :
    ∃ q : ℂ[X], q.natDegree ≤ 2 * n ∧ ∀ z : Circle, ‖q.eval (z : ℂ)‖ = ‖u z‖ := by
  obtain ⟨c, hc⟩ := hu
  refine ⟨∑ k ∈ Finset.Icc (-(n : ℤ)) n, Polynomial.C (c k) * X ^ (k + n).toNat, ?_, fun z ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact (natDegree_C_mul_X_pow_le _ _).trans (by lia)
  have h : (∑ k ∈ Finset.Icc (-(n : ℤ)) n, Polynomial.C (c k) * X ^ (k + n).toNat).eval (z : ℂ)
      = (z : ℂ) ^ n * u z := by
    rw [hc z, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [eval_C_mul, eval_X_pow, ← zpow_natCast, Int.toNat_of_nonneg (by lia),
      zpow_add₀ (Circle.coe_ne_zero z), zpow_natCast]
    ring
  rw [h, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]

/-- **Proposition 3.** Let `𝒵` be a Marcinkiewicz-Zygmund family for `L^∞` and `f ∈ C(𝕋)`. If `u n`
is a trigonometric polynomial of degree `n` that minimizes `max_{z ∈ 𝒵(2n)} |u n (z) - f(z)|`, then
`u n → f` uniformly. -/
theorem proposition3 (hZ : IsMZ ∞ Z) (f : C(Circle, ℂ)) (u : ℕ → Circle → ℂ)
    (hu : ∀ n, IsTrigPoly n (u n))
    (hmin : ∀ n v, IsTrigPoly n v →
      (⨆ j, ‖u n (Z.pt (2 * n) j) - f (Z.pt (2 * n) j)‖) ≤
        ⨆ j, ‖v (Z.pt (2 * n) j) - f (Z.pt (2 * n) j)‖) :
    TendstoUniformly u f atTop := by
  classical
  obtain ⟨C, hC, hMZ⟩ := hZ
  set g : ℂ → ℂ := fun z ↦ if h : z ∈ sphere (0 : ℂ) 1 then f ⟨z, h⟩ else 0 with hg
  have hgf : ∀ z : Circle, g z = f z := fun z ↦ by
    have h : (z : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    simp only [hg, dite_eq_left h]
    rfl
  have hgc : ContinuousOn g (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (sphere (0 : ℂ) 1).domRestrict g = fun z ↦ f ⟨z.val, z.property⟩ := by
      funext z
      simp only [Set.domRestrict_apply, hg]
      exact dite_eq_left z.property
    rw [this]
    exact f.continuous.comp (continuous_subtypeVal.subtype_mk _)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set η : ℝ := ε / (2 * C + 2) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N, v, hv, hgv⟩ := exists_isTrigPoly_norm_sub_le hgc hη0
  filter_upwards [eventually_ge_atTop N] with n hn x
  have hvn : IsTrigPoly n v := hv.mono hn
  have hfv : ∀ z : Circle, ‖v z - f z‖ ≤ η := fun z ↦ by
    rw [norm_sub_rev, ← hgf]; exact hgv z
  have hbdd : BddAbove (range fun j ↦ ‖u n (Z.pt (2 * n) j) - f (Z.pt (2 * n) j)‖) :=
    (finite_range _).bddAbove
  have h1 : (⨆ j, ‖u n (Z.pt (2 * n) j) - f (Z.pt (2 * n) j)‖) ≤ η :=
    (hmin n v hvn).trans (ciSup_le fun j ↦ hfv _)
  obtain ⟨q, hq, hqn⟩ := ((hu n).sub hvn).exists_polynomial
  have h2 := hMZ (2 * n) q hq
  rw [ite_eq_left rfl] at h2
  have h3 : (⨆ j, ‖q.eval (Z.pt (2 * n) j : ℂ)‖) ≤ 2 * η := by
    refine ciSup_le fun j ↦ ?_
    rw [hqn]
    have h4 := (le_ciSup hbdd j).trans h1
    have h5 := norm_sub_le_norm_sub_add_norm_sub (u n (Z.pt (2 * n) j)) (f (Z.pt (2 * n) j))
      (v (Z.pt (2 * n) j))
    rw [norm_sub_rev (f _)] at h5
    linarith [hfv (Z.pt (2 * n) j)]
  have h6 : ‖u n x - v x‖ ≤ C * (2 * η) := by
    rw [← hqn x]
    exact (h2 x).trans (mul_le_mul_of_nonneg_left h3 hC.le)
  have h7 : η * (2 * C + 2) = ε := by
    rw [hη]; field_simp
  rw [dist_comm, dist_eq_norm]
  have h8 := norm_sub_le_norm_sub_add_norm_sub (u n x) (v x) (f x)
  linarith [hfv x]

end MZ
