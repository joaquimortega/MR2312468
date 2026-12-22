/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.JensenUniqueness
public import MarcinkiewiczZygmund.Localization
public import MarcinkiewiczZygmund.Transfer
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Compactness (M14)

If all the weak limits are uniqueness sets, the second inequality holds for `p = ∞` and for degrees
slightly larger than `n`. A family of density larger than `1 / 2π` has this property.

## Implementation notes

* In the compactness argument the generation `n = 0` needs no separate treatment in the limit: the
  generations of the counterexamples tend to infinity because each single generation controls the
  polynomials of its degree (`exists_generation_bound`).
* The zeros of the limit are found by a direct `ε`-estimate, without choosing a sequence `t_k → t`.
* For the density theorem, the windows are first described in `Λ(n)` (`exists_window_lift`), then
  passed to the weak limit (`exists_window_of_isWeakLimit`).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {Z : TriangularFamily}

/-! ## The compactness argument -/

/-- A polynomial of degree at most `N`, bounded by `1` on the unit circle, is bounded by
`max 1 (|z| ^ N)`: the unit disc case. -/
private theorem norm_eval_le_one_of_norm_le_one {q : ℂ[X]}
    (hq : ∀ w : Circle, ‖q.eval (w : ℂ)‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ 1 := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    q.differentiable.diffContOnCl (fun w hw ↦ ?_) ?_
  · rw [frontier_ball _ one_ne_zero] at hw
    exact hq ⟨w, hw⟩
  · rw [closure_ball _ one_ne_zero]
    simpa using hz

/-- Outside the unit disc, by reflection of the polynomial. -/
private theorem norm_eval_le_pow_of_norm_le_one {q : ℂ[X]} {N : ℕ} (hN : q.natDegree ≤ N)
    (hq : ∀ w : Circle, ‖q.eval (w : ℂ)‖ ≤ 1) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖q.eval z‖ ≤ ‖z‖ ^ N := by
  have hrefl : ∀ x : ℂ, x ≠ 0 → (q.reflect N).eval x = x ^ N * q.eval x⁻¹ := fun x hx ↦ by
    have : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
    have h := eval₂_reflect_mul_pow (RingHom.id ℂ) x⁻¹ N q hN
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, inv_pow] at h
    rw [← h]
    field_simp
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz)
  have hcirc : ∀ w : Circle, ‖(q.reflect N).eval (w : ℂ)‖ ≤ 1 := fun w ↦ by
    rw [hrefl _ w.coe_ne_zero, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul,
      ← Circle.coe_inv]
    exact hq _
  have h := norm_eval_le_one_of_norm_le_one hcirc (z := z⁻¹)
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz)
  rwa [hrefl _ (inv_ne_zero hz0), inv_inv, norm_mul, norm_pow, norm_inv, inv_pow,
    inv_mul_le_iff₀ (pow_pos (one_pos.trans_le hz) N), mul_one] at h

/-- The polynomial `q`, read near the point `e^{iθ}` in the variable `w = n (t - θ) / 2π`, and
multiplied by a phase. -/
private def blowUp (q : ℂ[X]) (θ : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  q.eval (Circle.exp θ * Complex.exp (2 * π * w / n * Complex.I)) *
    Complex.exp (-(π * q.natDegree * w / n) * Complex.I)

private theorem differentiable_blowUp (q : ℂ[X]) (θ : ℝ) (n : ℕ) :
    Differentiable ℂ (blowUp q θ n) := by
  unfold blowUp
  refine (q.differentiable.comp ?_).mul ?_ <;> fun_prop

private theorem norm_blowUp_zero (q : ℂ[X]) (θ : ℝ) (n : ℕ) :
    ‖blowUp q θ n 0‖ = ‖q.eval (Circle.exp θ : ℂ)‖ := by
  simp [blowUp]

private theorem norm_blowUp_ofReal (q : ℂ[X]) (θ : ℝ) (n : ℕ) (x : ℝ) :
    ‖blowUp q θ n x‖ = ‖q.eval (Circle.exp (θ + 2 * π * x / n) : ℂ)‖ := by
  have h1 : (Circle.exp θ : ℂ) * Complex.exp (2 * π * x / n * Complex.I) =
      Circle.exp (θ + 2 * π * x / n) := by
    rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp (2 * π * x / n)]
    push_cast
    rfl
  have h2 : -(π * q.natDegree * (x : ℂ) / n) * Complex.I =
      ((-(π * q.natDegree * x / n) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rfl
  rw [blowUp, h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem norm_blowUp_le {q : ℂ[X]} (hq : ∀ w : Circle, ‖q.eval (w : ℂ)‖ ≤ 1) (θ : ℝ)
    {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (hdeg : (q.natDegree : ℝ) ≤ κ * n) (w : ℂ) :
    ‖blowUp q θ n w‖ ≤ Real.exp (π * κ * |w.im|) := by
  set N := q.natDegree with hNdef
  set z : ℂ := Circle.exp θ * Complex.exp (2 * π * w / n * Complex.I) with hzdef
  have hz : ‖z‖ = Real.exp (-(2 * π * w.im / n)) := by
    have : (2 * π * w / n * Complex.I).re = -(2 * π * w.im / n) := by
      rw [show 2 * (π : ℂ) * w / n = ((2 * π / n : ℝ) : ℂ) * w by push_cast; ring,
        Complex.mul_I_re, Complex.im_ofReal_mul]
      ring
    rw [hzdef, norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp, this]
  have he : ‖Complex.exp (-(π * N * w / n) * Complex.I)‖ = Real.exp (π * N * w.im / n) := by
    have : (-(π * N * w / n) * Complex.I).re = π * N * w.im / n := by
      rw [show -((π : ℂ) * N * w / n) = ((-(π * N / n) : ℝ) : ℂ) * w by push_cast; ring,
        Complex.mul_I_re, Complex.im_ofReal_mul]
      ring
    rw [Complex.norm_exp, this]
  have hNn : (N : ℝ) / n ≤ κ := div_le_of_le_mul₀ (Nat.cast_nonneg _) hκ hdeg
  have key : ‖blowUp q θ n w‖ ≤ Real.exp (π * (N / n) * |w.im|) := by
    rw [blowUp, ← hzdef, ← hNdef, norm_mul, he]
    rcases le_total 0 w.im with him | him
    · have h1 : ‖q.eval z‖ ≤ 1 := by
        refine norm_eval_le_one_of_norm_le_one hq ?_
        rw [hz, Real.exp_le_one_iff, neg_nonpos]
        positivity
      refine (mul_le_of_le_one_left (Real.exp_nonneg _) h1).trans_eq ?_
      rw [abs_of_nonneg him]
      ring_nf
    · have h1 : ‖q.eval z‖ ≤ ‖z‖ ^ N := by
        refine norm_eval_le_pow_of_norm_le_one le_rfl hq ?_
        rw [hz, Real.one_le_exp_iff, neg_nonneg]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) him) (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq ?_
      rw [hz, ← Real.exp_natCast_mul, ← Real.exp_add, abs_of_nonpos him]
      ring_nf
  exact key.trans (by gcongr)

/-- The points of a generation `n ≥ 1` of a separated family are different. -/
private theorem injective_pt (hZ : Z.IsSeparated) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (Z.pt n) := by
  obtain ⟨ε, hε, hsep⟩ := hZ
  intro j k hjk
  by_contra hne
  have h := hsep n j k hne
  rw [hjk, sub_self, norm_zero] at h
  exact h.not_gt (div_pos hε (by exact_mod_cast hn))

/-- One generation controls the polynomials of degree at most `n`. -/
private theorem exists_generation_bound (hZ : Z.IsSeparated) (hm : ∀ n, n ≤ Z.m n) (n : ℕ) :
    ∃ C : ℝ, ∀ q : ℂ[X], q.natDegree ≤ n → ∀ w : Circle,
      ‖q.eval (w : ℂ)‖ ≤ C * ⨆ j, ‖q.eval (Z.pt n j : ℂ)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun q hq w ↦ ?_⟩
    have hle := le_ciSup (Finite.bddAbove_range fun j ↦ ‖q.eval (Z.pt 0 j : ℂ)‖) 0
    rw [eq_C_of_natDegree_le_zero hq] at hle ⊢
    simp
  · obtain ⟨C, -, h⟩ :=
      exists_forall_norm_eval_le_of_injective (injective_pt hZ hn) (hm n)
    exact ⟨C, h⟩

/-- A normalized counterexample: if the second inequality fails with the constant `C`, then there is
a polynomial with `sup_𝕋 |q| = 1`, attained at `e^{iθ}`, which is at most `1 / C` on the
generation. -/
private theorem exists_normalized_of_not_revIneq {κ C : ℝ} (hC : 0 < C)
    (h : ¬ RevIneq Z ∞ κ C) :
    ∃ (n : ℕ) (q : ℂ[X]) (θ : ℝ), (q.natDegree : ℝ) ≤ κ * n ∧
      (∀ w : Circle, ‖q.eval (w : ℂ)‖ ≤ 1) ∧ ‖q.eval (Circle.exp θ : ℂ)‖ = 1 ∧
      ∀ j, ‖q.eval (Z.pt n j : ℂ)‖ ≤ 1 / C := by
  simp only [RevIneq, ite_true, not_forall, not_le] at h
  obtain ⟨n, q, hdeg, z, hz⟩ := h
  have hcont : Continuous fun w : Circle ↦ ‖q.eval (w : ℂ)‖ := by fun_prop
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Circle))
    hcont.continuousOn
  set M := ‖q.eval (w : ℂ)‖ with hM
  have hmax : ∀ v : Circle, ‖q.eval (v : ℂ)‖ ≤ M := fun v ↦ hw (mem_univ v)
  have hsup : 0 ≤ ⨆ j, ‖q.eval (Z.pt n j : ℂ)‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hMpos : 0 < M := (mul_nonneg hC.le hsup).trans_lt (hz.trans_le (hmax z))
  have hc : q.eval (w : ℂ) ≠ 0 := norm_pos_iff.1 hMpos
  have heval : ∀ v : ℂ,
      ‖(Polynomial.C (q.eval (w : ℂ))⁻¹ * q).eval v‖ = ‖q.eval v‖ / M := fun v ↦ by
    rw [eval_mul, eval_C, norm_mul, norm_inv, ← hM, inv_mul_eq_div]
  refine ⟨n, Polynomial.C (q.eval (w : ℂ))⁻¹ * q, Complex.arg w, ?_, fun v ↦ ?_, ?_, fun j ↦ ?_⟩
  · rwa [natDegree_C_mul (inv_ne_zero hc)]
  · rw [heval]
    exact div_le_one_of_le₀ (hmax v) hMpos.le
  · rw [Circle.exp_arg, heval, ← hM, div_self hMpos.ne']
  · rw [heval, div_le_div_iff₀ hMpos hC, one_mul, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) (hz.le.trans (hmax z))
    exact le_ciSup (Finite.bddAbove_range fun j ↦ ‖q.eval (Z.pt n j : ℂ)‖) j

/-- The compactness argument of Beurling. The conclusion is for degrees up to `κ n` with `κ > 1`. -/
theorem exists_revIneq_of_forall_isUniquenessSet (hZ : Z.IsSeparated) (hm : ∀ n, n ≤ Z.m n)
    (h : ∀ Λ, Z.IsWeakLimit Λ → IsUniquenessSet {f | MemBernstein f} Λ) :
    ∃ κ C : ℝ, 1 < κ ∧ 0 < C ∧ RevIneq Z ∞ κ C := by
  by_contra hcon
  have hbad : ∀ k : ℕ, ∃ (n : ℕ) (q : ℂ[X]) (θ : ℝ),
      (q.natDegree : ℝ) ≤ (1 + 1 / (k + 1)) * n ∧
      (∀ w : Circle, ‖q.eval (w : ℂ)‖ ≤ 1) ∧ ‖q.eval (Circle.exp θ : ℂ)‖ = 1 ∧
      ∀ j, ‖q.eval (Z.pt n j : ℂ)‖ ≤ 1 / (k + 1) := fun k ↦
    exists_normalized_of_not_revIneq (by positivity) fun hr ↦ hcon
      ⟨1 + 1 / (k + 1), k + 1, lt_add_of_pos_right 1 (by positivity), by positivity, hr⟩
  choose n q θ hdeg hq hone hsmall using hbad
  -- The generations of the counterexamples tend to infinity.
  have hne : ∀ N : ℕ, ∀ᶠ k in atTop, n k ≠ N := fun N ↦ by
    obtain ⟨C, hC⟩ := exists_generation_bound hZ hm N
    have hlim : Tendsto (fun k : ℕ ↦ C * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    filter_upwards [hlim.eventually_lt_const one_pos, eventually_ge_atTop N] with k hk hkN hnk
    have hdegN : (q k).natDegree ≤ N := by
      have h1 : (N : ℝ) / (k + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.lt_succ_of_le hkN
      have h2 : ((q k).natDegree : ℝ) < (N + 1 : ℕ) := by
        refine (hdeg k).trans_lt ?_
        rw [hnk, add_mul, one_mul, one_div_mul_eq_div]
        push_cast
        linarith
      exact Nat.le_of_lt_succ (by exact_mod_cast h2)
    have h1 := hC (q k) hdegN (Circle.exp (θ k))
    rw [hone k] at h1
    have hsup : ⨆ j, ‖(q k).eval (Z.pt N j : ℂ)‖ ≤ 1 / (k + 1) := by
      subst hnk
      exact ciSup_le (hsmall k)
    have hsup0 : 0 ≤ ⨆ j, ‖(q k).eval (Z.pt N j : ℂ)‖ :=
      Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have hC0 : 0 ≤ C := by
      by_contra! hC0
      linarith [mul_nonpos_of_nonpos_of_nonneg hC0.le hsup0]
    exact (h1.trans (mul_le_mul_of_nonneg_left hsup hC0)).not_gt hk
  have htop : Tendsto n atTop atTop := tendsto_atTop.2 fun N ↦ by
    have := (eventually_all_finset (Finset.range N)).2 fun i _ ↦ hne i
    filter_upwards [this] with k hk
    exact not_lt.1 fun hlt ↦ hk _ (Finset.mem_range.2 hlt) rfl
  obtain ⟨φ₀, hφ₀, hnφ₀⟩ := strictMono_subseq_of_tendsto_atTop htop
  -- Montel.
  set F : ℕ → ℂ → ℂ := fun k ↦ blowUp (q (φ₀ k)) (θ (φ₀ k)) (n (φ₀ k)) with hF
  have hFle : ∀ k w, ‖F k w‖ ≤ Real.exp (π * (1 + 1 / (φ₀ k + 1)) * |w.im|) := fun k w ↦
    norm_blowUp_le (hq _) _ (by positivity) (hdeg _) w
  have hloc : TauCeti.IsLocallyBoundedOn F univ := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun K _ hK ↦ ?_
    obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨Real.exp (π * 2 * ρ), fun k w hw ↦ (hFle k w).trans ?_⟩
    have hw' : ‖w‖ ≤ ρ := by simpa using hρ hw
    have h2 : (1 : ℝ) / (φ₀ k + 1) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
    gcongr
    · linarith
    · exact (Complex.abs_im_le_norm w).trans hw'
  obtain ⟨φ, g, hφ, hg, hlim⟩ := TauCeti.montel isOpen_univ
    (fun k ↦ (differentiable_blowUp _ _ _).differentiableOn) hloc
  have hgd : Differentiable ℂ g := differentiableOn_univ.1 hg
  -- The weak limit.
  set τ : ℕ → ℝ := fun k ↦ θ (φ₀ (φ k)) * n (φ₀ (φ k)) / (2 * π) with hτ
  obtain ⟨ψ, Λ, hψ, -, hconv⟩ := exists_subseq_weaklyConverges
    fun k ↦ (fun t ↦ t - τ k) '' Z.lift (n (φ₀ (φ k)))
  have hweak : Z.IsWeakLimit Λ :=
    ⟨fun k ↦ n (φ₀ (φ (ψ k))), fun k ↦ τ (ψ k), hnφ₀.comp (hφ.comp hψ), hconv⟩
  have hσ : Tendsto (fun k ↦ φ (ψ k)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hunif : TendstoLocallyUniformly (fun k ↦ F (φ (ψ k))) g atTop := by
    have := tendstoLocallyUniformlyOn_univ.1 hlim
    exact fun u hu x ↦ let ⟨v, hv, hev⟩ := this u hu x
      ⟨v, hv, hψ.tendsto_atTop.eventually hev⟩
  have hptw : ∀ w, Tendsto (fun k ↦ F (φ (ψ k)) w) atTop (𝓝 (g w)) := fun w ↦
    hunif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ w)
  have hsmall0 : Tendsto (fun k ↦ 1 / ((φ₀ (φ (ψ k)) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ₀.tendsto_atTop.comp hσ)
  have hgle : ∀ w, ‖g w‖ ≤ 1 * Real.exp (π * |w.im|) := fun w ↦ by
    have h1 : Tendsto (fun k ↦ Real.exp (π * (1 + 1 / (φ₀ (φ (ψ k)) + 1)) * |w.im|)) atTop
        (𝓝 (Real.exp (π * (1 + 0) * |w.im|))) :=
      (Real.continuous_exp.tendsto _).comp (((hsmall0.const_add 1).const_mul π).mul_const _)
    rw [add_zero, mul_one] at h1
    rw [one_mul]
    exact le_of_tendsto_of_tendsto' (hptw w).norm h1 fun k ↦ hFle _ w
  have hg0 : ‖g 0‖ = 1 := by
    refine tendsto_nhds_unique (hptw 0).norm (tendsto_const_nhds.congr fun k ↦ ?_)
    rw [hF]
    exact ((norm_blowUp_zero _ _ _).trans (hone _)).symm
  have hzero : ∀ t ∈ Λ, g t = 0 := fun t ht ↦ by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    have hε3 : 0 < ε / 3 := by positivity
    have hcont : Continuous fun x : ℝ ↦ g x := hgd.continuous.comp Complex.continuous_ofReal
    obtain ⟨ρ, hρ, hρg⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := t)) _ hε3
    have hU := (tendstoLocallyUniformly_iff_forall_isCompact.1 hunif)
      (closedBall (t : ℂ) 1) (isCompact_closedBall _ _)
    rw [Metric.tendstoUniformlyOn_iff] at hU
    have hev := (weaklyConverges_iff.1 hconv) |t| (min ρ 1) (lt_min hρ one_pos)
    have hbig : ∀ᶠ k in atTop, 1 ≤ n (φ₀ (φ (ψ k))) :=
      (hnφ₀.comp (hφ.comp hψ)).tendsto_atTop.eventually_ge_atTop 1
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ((hU _ hε3).and (hev.and
      ((hsmall0.eventually_lt_const hε3).and hbig))).exists
    obtain ⟨x, ⟨s, ⟨j, hj⟩, hsx⟩, hxt⟩ := hk2.2 t ht le_rfl
    have hsx' : s - τ (ψ k) = x := hsx
    have hxρ : dist x t < ρ := hxt.trans_le (min_le_left _ _)
    have hxmem : (x : ℂ) ∈ closedBall (t : ℂ) 1 := by
      rw [mem_closedBall, Complex.isometry_ofReal.dist_eq]
      exact (hxt.trans_le (min_le_right _ _)).le
    have h1 : ‖F (φ (ψ k)) x‖ < ε / 3 := by
      refine lt_of_le_of_lt ?_ hk3
      have hn0 : (n (φ₀ (φ (ψ k))) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk4)
      have harg : θ (φ₀ (φ (ψ k))) + 2 * π * x / n (φ₀ (φ (ψ k))) =
          2 * π * s / n (φ₀ (φ (ψ k))) := by
        rw [← hsx', hτ]
        field_simp
        ring
      rw [hF]
      dsimp only
      rw [norm_blowUp_ofReal, harg, hj]
      exact hsmall _ j
    have h2 := hk1 x hxmem
    have h3 := hρg hxρ
    rw [dist_eq_norm] at h2 h3
    have h4 : g t = F (φ (ψ k)) x + (g x - F (φ (ψ k)) x) - (g x - g t) := by ring
    have h5 := norm_sub_le (F (φ (ψ k)) x + (g x - F (φ (ψ k)) x)) (g x - g t)
    have h6 := norm_add_le (F (φ (ψ k)) x) (g x - F (φ (ψ k)) x)
    rw [← h4] at h5
    linarith
  have hgz := h Λ hweak g (memBernstein_of_norm_le hgd hgle) hzero
  rw [hgz] at hg0
  simp at hg0

/-! ## Density -/

/-- If `D⁻(𝒵) > 1 / 2π` then, for large `n`, every interval of a fixed length `R` contains at
least `ν > R` points of `Λ(n)`. -/
private theorem exists_window_lift (hZ : Z.IsSeparated)
    (hD : ENNReal.ofReal (1 / (2 * π)) < Z.lowerDensity) :
    ∃ (R : ℝ) (ν : ℕ), 0 < R ∧ R < ν ∧ ∀ᶠ n in atTop, ∀ y : ℝ,
      ∃ F : Finset ℝ, ν ≤ F.card ∧ (F : Set ℝ) ⊆ Z.lift n ∩ Ioo y (y + R) := by
  obtain ⟨a, ha, haD⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hD
  rw [← ENNReal.ofReal_coe_nnreal] at ha haD
  have ha' : 1 / (2 * π) < (a : ℝ) := (ENNReal.ofReal_lt_ofReal_iff'.1 ha).1
  obtain ⟨R, hR, hR0⟩ :=
    ((eventually_lt_of_lt_liminf haD).and (eventually_gt_atTop (0 : ℝ))).exists
  have hcount := eventually_lt_of_lt_liminf hR
  have hR' : 0 < R / (2 * π) := by positivity
  have haR : R / (2 * π) < a * R := by
    have := mul_lt_mul_of_pos_right ha' hR0
    rwa [one_div_mul_eq_div] at this
  refine ⟨R / (2 * π), ⌈(a : ℝ) * R⌉₊, hR', haR.trans_le (Nat.le_ceil _), ?_⟩
  filter_upwards [hcount, eventually_ge_atTop 1] with n hn hn1 y
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have harc : ∀ x : ℝ, ⌈(a : ℝ) * R⌉₊ ≤ Z.arcCount n x (R / n) := by
    intro x
    have hper : Function.Periodic (fun x ↦ Z.arcCount n x (R / n)) (2 * π) := fun x ↦ by
      simp only [arcCount_eq_arcCard, arcCard_add_two_pi]
    obtain ⟨x', hx', hxx'⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos x
    have hxx : Z.arcCount n x (R / n) = Z.arcCount n x' (R / n) := hxx'
    rw [hxx, Nat.ceil_le]
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using hR0)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul a.coe_nonneg] at hn
    have h1 := hn.trans_le (iInf₂_le x' (Ico_subset_Icc_self hx'))
    rw [← ENNReal.ofReal_natCast] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1.le
  set x : ℝ := 2 * π * y / n with hx
  let J := {j : Fin (Z.m n + 1) // ∃ t ∈ Ioo x (x + R / n), Circle.exp t = Z.pt n j}
  have hJ : ∀ j : J, ∃ s : ℝ, s ∈ Ioo y (y + R / (2 * π)) ∧
      Circle.exp (2 * π * s / n) = Z.pt n j.val := fun ⟨j, t, ht, htj⟩ ↦ by
    refine ⟨n * t / (2 * π), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ Real.two_pi_pos]
      have := mul_lt_mul_of_pos_left ht.1 hn0
      rw [hx, mul_div_cancel₀ _ hn0.ne'] at this
      linarith
    · rw [div_lt_iff₀ Real.two_pi_pos, add_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne']
      have := mul_lt_mul_of_pos_left ht.2 hn0
      rw [hx, mul_add, mul_div_cancel₀ _ hn0.ne', mul_div_cancel₀ _ hn0.ne'] at this
      linarith
    · rw [← htj]
      congr 1
      field_simp
  choose s hs hsj using hJ
  have hinj : Function.Injective s := fun i j hij ↦ by
    refine Subtype.ext (injective_pt hZ hn1 ?_)
    rw [← hsj, ← hsj, hij]
  have : Fintype J := Fintype.ofFinite J
  refine ⟨Finset.univ.map ⟨s, hinj⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact harc x
  · intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hu
    exact ⟨⟨_, hsj j⟩, hs j⟩

/-- The property of the windows passes to the weak limits, in slightly longer closed intervals. -/
private theorem exists_window_of_isWeakLimit (hZ : Z.IsSeparated) {R R' : ℝ} {ν : ℕ}
    (hRR' : R < R')
    (h : ∀ᶠ n in atTop, ∀ y : ℝ,
      ∃ F : Finset ℝ, ν ≤ F.card ∧ (F : Set ℝ) ⊆ Z.lift n ∩ Ioo y (y + R))
    {Λ : Set ℝ} (hΛ : Z.IsWeakLimit Λ) (y : ℝ) :
    ∃ F : Finset ℝ, ν ≤ F.card ∧ (F : Set ℝ) ⊆ Λ ∩ Icc y (y + R') := by
  obtain ⟨φ, τ, hφ, hconv⟩ := hΛ
  obtain ⟨δ, hδ, hsep⟩ := hZ.exists_lift_separated
  set η : ℝ := (R' - R) / 2 with hη
  have hη0 : 0 < η := half_pos (sub_pos.2 hRR')
  have hε : 0 < min η (δ / 3) := lt_min hη0 (by positivity)
  have hev := (weaklyConverges_iff.1 hconv) (|y| + R') _ hε
  obtain ⟨k, hk1, hk2, hk3⟩ := (hev.and ((hφ.tendsto_atTop.eventually h).and
    (hφ.tendsto_atTop.eventually_ge_atTop 1))).exists
  obtain ⟨F, hF, hFsub⟩ := hk2 (y + η + τ k)
  have hmem : ∀ u ∈ F, u - τ k ∈ (fun t ↦ t - τ k) '' Z.lift (φ k) ∧
      y + η < u - τ k ∧ u - τ k < y + η + R := fun u hu ↦ by
    obtain ⟨h1, h2, h3⟩ := hFsub hu
    exact ⟨⟨u, h1, rfl⟩, by linarith, by linarith⟩
  have hnear : ∀ u ∈ F, ∃ v ∈ Λ, |u - τ k - v| < min η (δ / 3) := fun u hu ↦ by
    obtain ⟨h1, h2, h3⟩ := hmem u hu
    refine hk1.1 _ h1 (abs_le.2 ⟨?_, ?_⟩)
    · linarith [neg_abs_le y]
    · linarith [le_abs_self y]
  choose! v hv hvu using hnear
  have hinj : InjOn v F := fun a ha b hb hab ↦ by
    by_contra hne
    have h1 := hsep (φ k) hk3 a (hFsub ha).1 b (hFsub hb).1 hne
    have h2 := (hvu a ha).trans_le (min_le_right _ _)
    have h3 := (hvu b hb).trans_le (min_le_right _ _)
    rw [hab, abs_lt] at h2
    rw [abs_lt] at h3
    have h4 : |a - b| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    exact h1.not_gt h4
  refine ⟨F.image v, by rwa [Finset.card_image_of_injOn hinj], fun w hw ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨-, h2, h3⟩ := hmem u hu
  have h4 := abs_lt.1 ((hvu u hu).trans_le (min_le_left _ _))
  exact ⟨hv u hu, by linarith [h4.2], by linarith [h4.1]⟩

/-- A set with at least `ν` points in every closed interval of length `R' < R''` contains a
perturbation of the lattice `(R'' / ν) ℤ`. -/
private theorem exists_perturbed_lattice {Λ : Set ℝ} {R' R'' : ℝ} {ν : ℕ} (hν : 0 < ν)
    (hR' : 0 ≤ R') (hR : R' < R'')
    (h : ∀ y : ℝ, ∃ F : Finset ℝ, ν ≤ F.card ∧ (F : Set ℝ) ⊆ Λ ∩ Icc y (y + R')) :
    ∃ γ : ℤ → ℝ, Function.Injective γ ∧ (∀ k, |γ k - k / (ν / R'')| ≤ R'') ∧ ∀ k, γ k ∈ Λ := by
  have hR'' : 0 < R'' := hR'.trans_lt hR
  have hνZ : (0 : ℤ) < ν := by exact_mod_cast hν
  have hchoose : ∀ i : ℤ, ∃ e : ℤ → ℝ, InjOn e (Ico 0 ν) ∧
      ∀ r ∈ Ico (0 : ℤ) ν, e r ∈ Λ ∩ Icc (i * R'') (i * R'' + R') := fun i ↦ by
    obtain ⟨F, hF, hsub⟩ := h (i * R'')
    let e : ℤ → ℝ := fun r ↦
      if hr : r.toNat < F.card then F.equivFin.symm ⟨r.toNat, hr⟩ else 0
    have hlt : ∀ r ∈ Ico (0 : ℤ) ν, r.toNat < F.card := fun r hr ↦
      lt_of_lt_of_le (by have := hr.1; have := hr.2; omega) hF
    have he : ∀ r (hr : r ∈ Ico (0 : ℤ) ν), e r = F.equivFin.symm ⟨r.toNat, hlt r hr⟩ :=
      fun r hr ↦ dite_eq_left (hlt r hr)
    refine ⟨e, fun r hr s hs hrs ↦ ?_, fun r hr ↦ ?_⟩
    · rw [he r hr, he s hs] at hrs
      have := congrArg Fin.val (F.equivFin.symm.injective (Subtype.ext hrs))
      have := hr.1
      have := hs.1
      simp only at *
      omega
    · rw [he r hr]
      exact hsub (F.equivFin.symm _).property
  choose e heinj he using hchoose
  have hmod : ∀ k : ℤ, k % ν ∈ Ico (0 : ℤ) ν := fun k ↦
    ⟨Int.emod_nonneg _ hνZ.ne', Int.emod_lt_of_pos _ hνZ⟩
  set γ : ℤ → ℝ := fun k ↦ e (k / ν) (k % ν) with hγ
  have hγmem : ∀ k, γ k ∈ Λ ∩ Icc ((k / ν : ℤ) * R'') ((k / ν : ℤ) * R'' + R') :=
    fun k ↦ he _ _ (hmod k)
  refine ⟨γ, fun a b hab ↦ ?_, fun k ↦ ?_, fun k ↦ (hγmem k).1⟩
  · have hle : ∀ a b : ℤ, γ a = γ b → a / (ν : ℤ) ≤ b / ν := fun a b hab ↦ by
      by_contra! hlt
      have h1 : ((b / ν : ℤ) : ℝ) + 1 ≤ (a / ν : ℤ) := by exact_mod_cast hlt
      have h2 := mul_le_mul_of_nonneg_right h1 hR''.le
      have h3 := (hγmem a).2.1
      have h4 := (hγmem b).2.2
      linarith
    have hdiv : a / (ν : ℤ) = b / ν := le_antisymm (hle a b hab) (hle b a hab.symm)
    have hr : a % (ν : ℤ) = b % ν := by
      simp only [hγ, hdiv] at hab
      exact heinj _ (hmod a) (hmod b) hab
    rw [← Int.mul_ediv_add_emod a ν, ← Int.mul_ediv_add_emod b ν, hdiv, hr]
  · have : (0 : ℝ) < ν := by exact_mod_cast hν
    have hk : (k : ℝ) / (ν / R'') = (k / ν : ℤ) * R'' + (k % ν : ℤ) * (R'' / ν) := by
      have : (k : ℝ) = ν * (k / ν : ℤ) + (k % ν : ℤ) := by
        exact_mod_cast (Int.mul_ediv_add_emod k ν).symm
      conv_lhs => rw [this]
      field_simp
    have h1 : (0 : ℝ) ≤ (k % ν : ℤ) * (R'' / ν) :=
      mul_nonneg (by exact_mod_cast (hmod k).1) (by positivity)
    have h2 : ((k % ν : ℤ) : ℝ) * (R'' / ν) ≤ R'' := by
      have : ((k % ν : ℤ) : ℝ) ≤ ν := by exact_mod_cast (hmod k).2.le
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
      field_simp
    have h3 := (hγmem k).2.1
    have h4 := (hγmem k).2.2
    rw [hk, abs_le]
    constructor <;> linarith

/-- If `D⁻(𝒵) > 1 / 2π`, the weak limits of `𝒵` are uniqueness sets for the Bernstein class. -/
theorem isUniquenessSet_of_lt_lowerDensity (hZ : Z.IsSeparated)
    (hD : ENNReal.ofReal (1 / (2 * π)) < Z.lowerDensity) {Λ : Set ℝ} (hΛ : Z.IsWeakLimit Λ) :
    IsUniquenessSet {f | MemBernstein f} Λ := by
  intro f hf h0
  obtain ⟨R, ν, hR, hRν, hwin⟩ := exists_window_lift hZ hD
  set R' : ℝ := (R + ν) / 2 with hR'
  set R'' : ℝ := (R' + ν) / 2 with hR''
  have h1 : R < R' := by linarith
  have h2 : R' < R'' := by linarith
  have h3 : R'' < ν := by linarith
  have hν : 0 < ν := by exact_mod_cast hR.trans hRν
  obtain ⟨γ, hinj, hγ, hγΛ⟩ := exists_perturbed_lattice hν (hR.trans h1).le h2
    (exists_window_of_isWeakLimit hZ h1 hwin hΛ)
  obtain ⟨M, hM⟩ := hf.bounded
  refine eq_zero_of_forall_perturbed_lattice (t := 1) (D := ν / R'') (M := M) zero_le_one
    ?_ hf.differentiable (fun z ↦ ?_) hinj hγ fun k ↦ h0 _ (hγΛ k)
  · rwa [one_lt_div (by linarith)]
  · rw [mul_one]
    exact hf.norm_le hM z

end MZ
