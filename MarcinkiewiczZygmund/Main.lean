/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcinkiewiczZygmund.Approximation
public import MarcinkiewiczZygmund.Classical
public import MarcinkiewiczZygmund.Compactness
public import MarcinkiewiczZygmund.Density
public import MarcinkiewiczZygmund.NoMinimal
public import MarcinkiewiczZygmund.Perturbation

/-!
# Main results (M15)

Theorems 13, 15 and 19, Corollary 20, the remark on roots of unity, and counterexamples to three
statements as printed.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace MZ

variable {p : ℝ≥0∞} {Z : TriangularFamily}

/-- **Theorem 13**, sufficiency: a separated family with `m_n ≥ n` and `D⁻(𝒵) > 1 / 2π` is a
Marcinkiewicz-Zygmund family for all `1 ≤ p ≤ ∞`. The hypothesis `m_n ≥ n`, which is necessary, is
missing in the paper (N-02). -/
theorem theorem13_sufficiency (hZ : Z.IsSeparated) (hm : ∀ n, n ≤ Z.m n)
    (hD : ENNReal.ofReal (1 / (2 * π)) < Z.lowerDensity) (hp : 1 ≤ p) : IsMZ p Z := by sorry

/-- **Theorem 13**, necessity: if a separated family is a Marcinkiewicz-Zygmund family for some
`1 ≤ p ≤ ∞`, then `D⁻(𝒵) ≥ 1 / 2π`. -/
theorem theorem13_necessity (hZ : Z.IsSeparated) (hp : 1 ≤ p) (h : IsMZ p Z) :
    ENNReal.ofReal (1 / (2 * π)) ≤ Z.lowerDensity := by sorry

/-- **Theorem 15.** A separated family is a Marcinkiewicz-Zygmund family for `p = ∞` if and only if
`m_n ≥ n` for all `n` and `D⁻(𝒵) > 1 / 2π`. -/
theorem theorem15 (hZ : Z.IsSeparated) :
    IsMZ ∞ Z ↔ (∀ n, n ≤ Z.m n) ∧ ENNReal.ofReal (1 / (2 * π)) < Z.lowerDensity := by sorry

/-- **Theorem 19**, corrected (N-11): a separated family is a Marcinkiewicz-Zygmund family for
`p = ∞` if and only if `m_n ≥ n` for all `n` and all its weak limits are uniqueness sets for the
Bernstein class. -/
theorem theorem19 (hZ : Z.IsSeparated) :
    IsMZ ∞ Z ↔ (∀ n, n ≤ Z.m n) ∧
      ∀ Λ, Z.IsWeakLimit Λ → IsUniquenessSet {f | MemBernstein f} Λ := by sorry

/-- **Corollary 20.** If `𝒵` is a Marcinkiewicz-Zygmund family for `p = ∞`, there is `ε > 0` such
that the inequality holds for the polynomials of degree at most `(1 + ε) n`. -/
theorem corollary20 (h : IsMZ ∞ Z) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (n : ℕ) (q : ℂ[X]), (q.natDegree : ℝ) ≤ (1 + ε) * n →
      ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤ C * ⨆ j, ‖q.eval (Z.pt n j : ℂ)‖ := by sorry

/-- **Corollary 20** in the printed form, for `n` large: `𝒵'(n) = 𝒵([n(1 - ε)])` satisfies the
Marcinkiewicz-Zygmund inequality for `p = ∞`. -/
theorem corollary20_rescale (h : IsMZ ∞ Z) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℂ[X], q.natDegree ≤ n →
      ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤
        C * ⨆ j, ‖q.eval ((Z.rescale (1 - ε)).pt n j : ℂ)‖ := by sorry

/-- **Remark after Theorem 13.** The roots of unity of order `M n + 1`, where `(1 + ε) n ≤ M n ≤ C
n`, are a Marcinkiewicz-Zygmund family for all `1 ≤ p ≤ ∞`. For `p = 1` this answers a question of
Lubinsky. -/
theorem isMZ_rootsFamily {M : ℕ → ℕ} {ε C : ℝ} (hε : 0 < ε)
    (hM : ∀ n : ℕ, (1 + ε) * n ≤ M n) (hMC : ∀ n : ℕ, 1 ≤ n → (M n : ℝ) ≤ C * n) (hp : 1 ≤ p) :
    IsMZ p (rootsFamily M) := by sorry

/-- The sufficiency in Theorems 13 and 15 is false as printed, without the hypothesis `m_n ≥ n`: the
density does not see a finite number of generations (N-02). -/
theorem theorem13_printed_false :
    ∃ Z : TriangularFamily, Z.IsSeparated ∧ (∀ n, 1 ≤ Z.m n) ∧
      ENNReal.ofReal (1 / (2 * π)) < Z.lowerDensity ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ¬ IsMZ p Z := by sorry

/-- Theorem 19 is false as printed, with the space `ℱ` of Definition 18 (N-11). -/
theorem theorem19_printed_false :
    ∃ Z : TriangularFamily, Z.IsSeparated ∧ (∀ n, n ≤ Z.m n) ∧
      (∀ Λ, Z.IsWeakLimit Λ → IsUniquenessSet printedF Λ) ∧ ¬ IsMZ ∞ Z := by sorry

/-- Corollary 20 is false as printed, for small `n` (N-13). -/
theorem corollary20_printed_false :
    ∃ Z : TriangularFamily, IsMZ ∞ Z ∧ ∀ ε : ℝ, 0 < ε → ¬ IsMZ ∞ (Z.rescale (1 - ε)) := by
  refine ⟨rootsFamily fun n ↦ 2 * n, isMZ_rootsFamily (ε := 1) (C := 2) one_pos
    (fun n ↦ by push_cast; norm_num) (fun n _ ↦ by push_cast; norm_num) le_top, fun ε hε h ↦ ?_⟩
  have := h.le_m le_top 1
  have h0 : ⌊((1 : ℕ) : ℝ) * (1 - ε)⌋₊ = 0 := Nat.floor_eq_zero.2 (by push_cast; linarith)
  simp only [TriangularFamily.rescale, rootsFamily, h0] at this
  omega

end MZ
