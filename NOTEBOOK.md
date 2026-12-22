# Notebook — errors, gaps, clarifications and simplifications

J. Ortega-Cerdà, J. Saludes, *Marcinkiewicz-Zygmund inequalities*, J. Approx. Theory 145 (2007), 237–252. Pages are those of the journal.
Kinds: **E** error in a statement or in a proof; **G** gap; **C** clarification; **T** misprint; **S** simplification found in the formalization.

## Statements
* **N-01** (C, p. 237–238, (1), (2)). The factors `1/n`, `1/m_n` have no meaning for `n=0`, `m_0=0`; in particular for a minimal family (`m_n=n`). Read `n≥1`, or divide by `n+1`, `m_n+1` (this is done in Lean; the two are equivalent for `n≥1`: `isMZ_iff_isMZPrinted`).
* **N-02** (E, p. 245 and 250, Theorems 13 and 15). `D⁻(𝒵)>1/2π` does not see a finite number of generations, but Definition 1 is about all of them. If `𝒵(2)` has two points, `𝒵` is not an M–Z family, whatever the other generations are (`theorem13_printed_false`). Add the hypothesis `m_n ≥ n` for all `n` (necessary by p. 238), or ask for (2) only for `n≥n₀`. With `m_n≥n` the finitely many generations have finite constants, because the points are different.
* **N-03** (T, p. 239). "a characterization in Theorem 3" should be Theorem 9.
* **N-04** (C, p. 240, Theorem 4). For `p≥1` this is in Zygmund. For `0<p<1` with the constant `n` the result is of V. V. Arestov (1981). Only `p≥1` is used. `blueprint/M02` has a short proof for all `p>0`, from Mahler's inequality for `M(q')`.
* **N-05** (C, Definition 10, p. 244). `1≤j,k` should be `0≤j,k`; `n≥1`.
* **N-11** (E, p. 250, Definition 18 and Theorem 19). With `r∈ℚ∩[-π,π]` the theorem is false (`theorem19_printed_false`): let `𝒵(n)` be the `n` roots of unity of order `n` and the point `e^{iπ/n}`. It is separated, `m_n=n`, and it is not M–Z for `p=∞` (remark after Theorem 5). All `Λ∈W(𝒵)` contain some `ℤ+c`, and `ℤ+c` is a uniqueness set for `ℱ`: for a finite sum `g` of exponentials `e^{irx}`, `r∈ℚ`, `sup_ℝ|g|=sup_{ℤ+c}|g|`, since `π` is irrational. Frequencies in `πℚ` do not repair it (found by the referee rv0; not formalized): let `Λ(n)` have spacing `√2` on an interval of length `≃√n` and spacing `1/2` elsewhere. Every weak limit contains a half line of `√2ℤ+c` or of `½ℤ+c`, and the means of `f` over it give all the Bohr coefficients of `f`, because no two different frequencies in `πℚ∩[-π,π]` differ by an element of `√2πℤ` or of `4πℤ`; so all the weak limits are uniqueness sets. But `D⁻(𝒵) ≤ 1/(2√2π)`, and `𝒵` is not M–Z. The proof of Corollary 20 needs the theorem with the whole Bernstein class in the place of `ℱ`; this version is true and is proved here (`theorem19`), with the condition `m_n≥n` (N-02). The hypothesis that `𝒵` is separated is not printed in Theorem 19, and is needed for the proof.
* **N-12** (E, p. 250, Definition 17). `W(𝒵)` must be defined with subsequences `Σ(n_k)`. As printed, `W(𝒵)` is empty if, for instance, the even and the odd generations are of different kinds, and then the condition of Theorem 19 is empty.
* **N-13** (E, p. 250, Corollary 20). (a) It is a statement for `p=∞`; for `1<p<∞` it fails for the minimal families, for instance the roots of unity of order `n+1`. (b) For small `n` it fails also for `p=∞`: `𝒵'(1)=𝒵(0)` can have one point (`corollary20_printed_false`). Correct forms: the inequality in the generation `n` holds for degrees `≤(1+ε)n` (`corollary20`), or `𝒵'(n)=𝒵([n(1-ε)])` for `n≥n₀` (`corollary20_rescale`).

## Proofs
* **N-06** (G/S, p. 241, Theorem 5). The operators `Q_n` are bounded in `L¹`, but a limit `Q` exists only in a weak sense, with values in the measures; one needs the theorem of F. and M. Riesz to land in `H¹`. A shorter proof: the average of the interpolation operators over the rotations is the partial sum operator, and the function `∑_{1≤|k|≤n}z^k/k` finishes for `p=∞` and, by duality with the Fejér kernel, for `p=1`. Neither the separation of the points nor Lemma 7 nor the Poisson kernel is needed.
* **N-07** (C, p. 241–242, Lemma 7). (a) The last part takes `1-1/n<r<1` and uses (5) for `1<r^{-1}<n/(n-1)`, outside of its range `r<(n+1)/n`. It should be `n/(n+1)≤r<1`, `1<r^{-1}≤(n+1)/n`. (b) For `p=∞`, `I_∞(r)` should be `‖q_r‖_∞`, `O(R^n)`, and `|q|` instead of `|q|^p`. (c) (S) The convexity is not needed: `‖q_r‖_p ≤ r^n‖q‖_p` for `r≥1` is the monotonicity for the reflected polynomial `z^n\overline{q(1/\bar z)}`. (d) It holds for all `p>0`. (e) The proof of Theorem 5 uses `r=1-1/n`, outside of the range of the Lemma; for `n=1` it is `r=0` and the nodes coincide.
* **N-08** (C, p. 242, Corollary 8). The radii between `1-1/n` and `n/(n+1)` are not covered by Lemma 7, but only the upper bound is needed there, and it is Lemma 6.
* **N-09** (E, p. 243, Theorem 9, converse). `‖q_m‖_p^p ≃ 1/m` is false for `p=1` (`‖q_m‖_1≃(log m)/m`): the roots of unity are not an M–Z family for `p=1`, by Theorem 5. So the proof does not cover `p=1`. Take `q_m²` with `m≃n/2` instead of `q_m`: `‖q_m²‖_p^p=‖q_m‖_{2p}^{2p}≃1/m` for all `p≥1`. With this, the Bernstein inequality is not needed: `|q_m(e^{iθ})-1| ≤ m|θ|`. Also `(m-1)^{-1}` is not defined for `m=1`, and `𝒲(m)` with `m` points is a generation for the degree `m-1`. In the direct part, the points of `C_n` are in at most `C'm_n/n` discs, with another constant.
* **N-10** (C, p. 244–245, Theorem 11). (a) "the closest point in `𝒵_n`" should be "in `𝒵'(n)`". (b) "Since `𝒵'` is separated then `m'_n≃n`": the separation gives `m'_n≲n`; `m'_n≥n` follows from the second inequality, just proved. (c) (T) "we cannot apply the Lemma" should be "we can apply the Lemma": the next display applies it, to a family with repeated points. (S) A maximal `ε/n`-separated subset simplifies the selection. (d) The proofs of Lemma 12 and Theorem 11 are written for `p<∞`; for `p=∞` use `|q(z)-q(z^*)| ≤ C|z-z^*|n‖q‖_∞`.
* **N-14** (C, p. 244, Lemma 12). For complex values there is no point `z̃` with an exact mean value formula; take the point of the arc where `|q'|` is maximal (with `C_p=(π/2)^p`, from the arc to the chord). `1/m_m` should be `1/m_n`; the sums start at `j=0`. The constants of `𝒵̃` in (6) depend only on those of `𝒵`.
* **N-15** (T, p. 246). `D⁻(𝒵)>1` and `D⁻(𝒵)>1+ε` should be `>1/2π`, `>(1+ε)/2π`. In the display before "Thus, we have proved", a constant `C` is missing in the last term.
* **N-16** (G, p. 246–247, Theorem 13, from `p=1,∞` to all `p`). The operators `R_n^{-1}` are defined on subspaces of `ℂ^{m_n}` that are not all the space, so the interpolation theorem does not apply to them directly. One can use the operator `v ↦ ∑_jv_ja_n(\bar wz_{n,j})g_j(w)`, defined on all `ℂ^{m_n}`; then the `g_j` must be measurable in `w`. (S) Neither duality nor interpolation is needed: `|r(w)|=|r(w)a_n(1)| ≤ C max_j|r(z_{n,j})a_n(\bar wz_{n,j})|`, so `|r(w)|^p ≤ C^p∑_j|r(z_{n,j})|^p|a_n(\bar wz_{n,j})|^p`; integrate in `w`. This gives all `1≤p<∞` at once. The same argument gives Lemma 14 for all exponents.
* **N-17** (C, p. 246). The constant in Beurling's theorem must be uniform in the sequences `Λ(n)` with the same `ε`, `R`, `δ`. A direct argument by normal families for the polynomials gives it, with only Jensen's formula for the limit function.
* **N-18** (T, p. 247–248, Lemma 14). The functions `g` are those of the generation `[n(1+δ)]`. "take polynomials `b_n`" should be `a_n`.
* **N-19** (G, p. 248). Lemma 14 and the case `p=2` give information only on the generations `[n(1+δ)]` of `𝒵`. To have all: for a generation `N` use the degrees `n≤N/(1+δ)`.
* **N-20** (E, p. 248–249, (16) and the last display of p. 249). A factor `1/n` is missing in the left side of (16) (for the roots of `z^n=-1` the two sides are `≃n²/R` and `≃n/R`). The factor of the last display of p. 249 should be `1/n²`. The two slips compensate each other.
* **N-21** (C, p. 249). `𝒫_n` has dimension `n+1`: with the roots of unity of order `n+1` the functions `k(·,w_j)` are orthogonal and are their own dual basis up to a factor.
* **N-22** (E, p. 250). `#{w_j∈I(t)}` is `≃t/π`, not `t`: `I(t)` has length `2t/n`. With `t` the conclusion would be `D⁻≥1/2`, which is false.
* **N-23** (T, p. 250). `D⁻(𝒵)>D⁻(𝒵')≥2π` should be `≥1/(2π)`.
* **N-24** (G/S, p. 250, Theorem 19). "With the same arguments as in [1]". Those arguments use the duality between sampling and balayage. A short direct proof that an M–Z family for `p=∞` has only uniqueness sets as weak limits: the sampling inequality passes to the functions of the Bernstein class that tend to `0` at infinity. If `f=0` on `Λ`, apply it to `f(z)∑_{λ∈F}±1/(z-λ)`, `F⊂Λ` finite: `|f(x)|∑_{λ∈F}1/|x-λ| ≤ C sup|f'|`, and `∑_Λ1/|x-λ|=∞` because `Λ` is relatively dense.
* **N-25** (T, p. 251). For `I=z^n`, `K_I²` is the space of the polynomials of degree `≤n-1`. For `𝒫_n` take `I=z^{n+1}`, also in the definition of `I_n`.

* **N-26** (C, p. 238, Definition 1). It should say that `C_p` does not depend on `n`.
* **N-27** (C, p. 239). "A full characterization for `p=∞` is given by Theorem 15" is for separated families; the general case uses Theorem 11 (`corollary20` is done in this way).
* **N-28** (C, p. 247, Remark after Theorem 13). `[n(1+ε)]=n` if `n<1/ε`, and the roots of unity of order `n` are not enough for degree `n`. One needs also `[n(1+ε)]≥n+1`. The last sentence is about the roots of order `n+1`.
* **N-29** (G, p. 241, `p=∞` in Theorem 5). "The same proof" gives an operator with values in `H^∞`, where the polynomials are not dense. The averaging of N-06 covers `p=1` and `p=∞`.
* **N-30** (T). p. 237: `ω_{n,j}` and `w_{n,j}` are the same points. p. 247: `b_n` is not defined if `εn<8`. Reference [14]: "A 1 weights" should be "`A_∞` weights".
* **N-31** (C, p. 237 and Theorem 9). The points of a generation must be counted with multiplicity: if all the points of `𝒵(n)` are `1` and `𝒵(n)` is read as a set, (6) holds and (7) fails. Lemma 12 and Theorem 11 also use families with repeated points. In Lean the generations are indexed families.
* **N-32** (C, p. 248). "Assume that `𝒵` is a `L²` M–Z family": it must be separated, since (16) is used.
* **N-33** (T). p. 240: `n‖p‖_1 ≃ 1` gives `‖p'‖_1 ≲ 1`, not `≃`. p. 249: `|w_j-z_s| ≥ r/n` is for the arc; for the chord it is `≳ r/n`. The constants of Lemma 7 do not depend on `r`, and the `ε` of Lemma 12 depends on `p`.

The entries were checked by an independent audit of the paper (`reviews/rv0_paper_audit.md`), which also found the second example of N-11 and N-26 to N-30; N-31 and N-32 were found when the corrected text was written.

## How the formalized proofs compare with those of the paper
The rule is to follow the argument of the paper, and to complete the proofs down to the axioms, with the quoted results. **No result of the literature is a hypothesis.** The differences:

| Result | Proof in the paper | Proof in Lean | Reason |
|---|---|---|---|
| (1), classical inequalities | quoted | exact quadrature at the roots of unity, duality, M. Riesz's theorem (also proved: a subharmonic function of `F`, duality for `p>2`) | quoted result, completed |
| Example 2 | `p_n=1+…+z^n`, classical inequality | the same polynomial; the lower bound of its norm comes from the value at the missing point | the reduction by rotations is not needed |
| Proposition 3 | Weierstrass | the same | – |
| Theorem 4 | quoted | Mahler's inequality, averages over `q-wz^n` | quoted result, completed, for all `p>0` |
| Theorem 5 | a bounded projection `L¹→H¹` as a limit of the interpolation operators `Q_n` | **different**: the average of `Q_n` over the rotations is the partial sum of the Fourier series | the limit has a gap (N-06, N-29) |
| Lemma 6 | quoted | the submean property of `\|f\|^p` in the variable `log z` | quoted result, completed |
| Lemma 7 | log-convexity, comparison with `R→∞` | **different** for `r>1`: monotonicity for the reflected polynomial | simplification (N-07); the argument of the paper is right |
| Corollary 8 | Lemma 7 | the same, and Lemma 6 for the small radii | N-08 |
| Theorem 9, (6)⟹(7) | submean property in discs, Corollary 8 | the same | – |
| Theorem 9, (7)⟹(6) | the test polynomial `q_m`, by contradiction | the same idea with the square of the polynomial, directly | the proof fails for `p=1` (N-09) |
| Lemma 12 | intermediate points, Theorem 9 for `q'`, Bernstein | the same; `p=∞` is added | N-10, N-14 |
| Theorem 11 | selection of points in small intervals, Lemma 12, (6) | the same, with a maximal separated subset | simplification of the selection (N-10) |
| Theorem 13, sufficiency, `p=∞` | Beurling's theorem on sampling for the sequences `Λ(n)`, quoted | the normal families argument is applied to the polynomials, and Jensen's formula to the limit function | the uniformity of the constant is a gap (N-17); in this way Beurling's theorem is not needed |
| Theorem 13, sufficiency, `p<∞` | multiplication by `a_n(\bar wz)`; functions `g_j` by duality; `p=1`, and interpolation of operators | the same multiplication; **no duality and no interpolation** | the interpolation has a gap (N-16) |
| Lemma 14 | multiplication by a localized polynomial, Hölder, duality | the same multiplication, without duality | N-16 |
| Theorem 13, necessity | Lemma 14 and Ramanathan–Steger, with the trace of `P_IP_S` | the same comparison with the reproducing kernels at the roots of unity and the dual frame; the trace is replaced by a comparison of dimensions with vectors orthogonal to the dual frame | N-19, N-21; the comparison was already formalized (MR2277823) |
| Theorem 15 | Theorem 19, Corollary 20, Theorem 13 | the same | – |
| Theorem 19 | "with the same arguments as in [1]" | a direct proof | N-11, N-24; the statement is corrected |
| Corollary 20 | from Theorem 19 | the same | N-13 |

## Not formalized
Section 3. It is not used in the rest of the paper.
* **Theorem 21** (K. Seip, *Interpolation and sampling in spaces of analytic functions*, 2004) is quoted there, and nothing is deduced from it. It is left out, and it is not a hypothesis of any statement, because its proof is very heavy with the present libraries. The implication that gives the inner function `J` needs Nehari's theorem (a left invertible Toeplitz operator with unimodular symbol has its symbol at distance less than `1` from `H^∞`) and the inner–outer factorization in the disc; the kernel of the restriction to `Γ` needs infinite Blaschke products; and the equivalence of the norms needs the interpolation theorem of Carleson and of Shapiro and Shields in `H²`. We found none of them in Mathlib or in Tau Ceti (search by keyword, December 2026), which have the Hardy space of the circle and the elementary theory of Toeplitz operators. The weight `ω_I` is not specified in the paper, and "Carleson sequence" must mean here an interpolating sequence.
* The comments on `K²_I`, on the Toeplitz operators `T_n` and on the Widom–Devinatz theorem.

The remarks of the introduction on tomography are not formalized either.
