# MR2312468: independent audit of the paper (referee rv0)

Source of record: `literature/2007JApprox.pdf` (17 PDF pages, journal pp. 237-252), all pages read as images.
TeX lines refer to `literature/jat05-0663.tex`. No Lean was run.

Severity: **F** = statement false as printed, **G** = gap or false proof step (statement survives), **H** = missing hypothesis or convention, **M** = misprint, wrong constant or wrong reference.

## Part A. My own list (written before opening NOTEBOOK.md)

### Statements that are false as printed
- **A1 (F) Theorem 19 with Definition 18 (p. 250).** F is spanned by e^{irz} with r in Q ∩ [-π,π], so ±π are not frequencies. Counterexample: Z(n) = (n+1)-th roots of unity. Then Λ(n) = (n/(n+1))ℤ and W(Z) = {ℤ + c}. If f in F vanishes on ℤ + c, the spectrum of f lies in (-π,π), so distinct frequencies are not congruent mod 2π, the means over k of f(k+c)e^{-ir(k+c)} give every Bohr coefficient, and f = 0. So all Λ in W(Z) are uniqueness sets for F, but Z is not L^∞ M-Z (Lebesgue constant ~ log n; numerically 2.36, 3.62, 4.94 for n = 8, 64, 512). Replacing Q by πQ (needed anyway: the functions attached to polynomials have frequencies 2πk/n - π) does not save it: with α = √2 and Z(n) = the ⌈n/√2⌉-th roots, W(Z) = {√2ℤ + c}; aliasing needs r - r' in √2πℤ, which meets πQ only at 0, so again every Λ is a uniqueness set for F, while Z(n) has fewer than n+1 points for large n. Repair: use the whole Bernstein class in place of F.
- **A2 (F) Theorem 19 with Definition 17.** W(Z) uses limits of the full sequence Σ(n), n → ∞. It must use subsequences n_k → ∞. Counterexample: Z(n) = 2(n+1)-th roots for even n, (n+1)-th roots for odd n. No sequence of translates converges, W(Z) is empty, the condition holds vacuously, and Z is not L^∞ M-Z. Theorem 19 also needs "separated".
- **A3 (F) Corollary 20.** (a) p = ∞ is not stated and is essential: for p = 2 the (n+1)-th roots are M-Z, but Z'(n) = Z([n(1-ε)]) has at most n points. (b) Also false for p = ∞ because of the floor: [n(1-ε)] = n-1 for 1 ≤ n ≤ 1/ε, so Z'(1) = Z(0), and Z(0) may be one point, which does not control P_1. With ⌈n(1-ε)⌉, or "for all n ≥ n_0", (b) disappears.
- **A4 (F/H) Theorem 13 (sufficiency), Theorem 15 ("if") and Theorem 19 ("if").** D^- and W(Z) see only n → ∞, while Definition 1 asks for every n. A separated family with Z(1) = {1} and 2(n+1)-th roots otherwise has D^- = 1/π and is not M-Z. Add "Z(n) has at least n+1 distinct points for every n" (then the finitely many small n follow by finite dimension), or read M-Z for n ≥ n_0.
- **A5 (F) Inequality (16) (p. 248)** is false by a factor n. For separated points the left side is ~ n²/R and the right side is ~ n/R. Computed ratio left/right at R = 5: 7.5, 30.1, 120.6 for n = 50, 200, 800; with 1/n on the left it is 0.15 for all three.
- **A6 (F) K_I² for I = z^n (p. 251)** is the space of polynomials of degree ≤ n-1. For P_n one needs I = z^{n+1}, also in "I_n = z^n".

### Conventions and missing hypotheses
- **A7 (H) n = 0 and normalisation.** Definition 1 divides by m_n, and m_0 = 0 is allowed (m_n + 1 points). (1) divides by n; Lemma 7, Corollary 8, (6), Definition 10 and Lemma 12 are undefined at n = 0. Take n ≥ 1, or divide by m_n + 1.
- **A8 (H) Definition 1** does not say that C_p is independent of n (said only for (1)). Without this every statement is empty.
- **A9 (H) Indexing.** Points are indexed 0..m_n in Definition 1, 1..m_n from Definition 10 on, and both in (14)-(15); R_n maps into C^{m_n} although there are m_n + 1 points.
- **A10 (H) "A full characterization for p = ∞ is given by Theorem 15" (p. 239)** holds only for separated families; the general case needs Theorem 11 for p = ∞.
- **A11 (H) Theorem 11 and Lemma 12 for p = ∞.** The proofs use p-th power sums, Theorem 9 and (6), which are for p < ∞. The result is true, by the shorter argument |q(z) - q(z*)| ≤ Cε‖q‖_∞.
- **A12 (H) Remark after Theorem 13.** The [n(1+ε)]-th roots with n < 1/ε are the n-th roots, on which z^n - 1 vanishes. One needs [n(1+ε)] ≥ n+1. Also "the n-roots of unity are not enough" is trivial for the same reason; Theorem 5 is about the (n+1)-th roots.

### Gaps and wrong steps in proofs
- **A13 (G) Theorem 9, converse, p = 1 (p. 243).** (8) is false for p = 1: roots of unity are M-Z only for 1 < p < ∞, and ‖q_m‖_1 ~ (log m)/m. Computed m‖q_m‖_1 = 9.8, 13.3, 16.8, 20.3, 23.9 for m = 4, 16, 64, 256, 1024. Repair: test with a square q_k², k ~ n/2, since ‖q_k²‖_1 = ‖q_k‖_2² = 2π/k. This matters, because p = 1 is used in Theorem 11.
- **A14 (G) (8)-(11), constants.** (8) gives 1/(N-1) but (11) uses 1/N; N = 1 divides by 0. W(m) has m points, so it is a generation for degree ≤ m-1, not m. A larger C repairs all of this.
- **A15 (G) Theorem 9, direct part.** A point of C_n lies in at most an absolute constant times Cm_n/n discs, not Cm_n/n: the arc T ∩ D(w,1/n) can have length up to π/n (n = 1) and about 2/n for large n.
- **A16 (G) Theorem 5, n = 1.** The radius 1 - 1/n is 0, so all the nodes coincide and p_n is undefined. Start at n = 2.
- **A17 (G) Lemma 7 range.** Its statement covers r ≥ n/(n+1), but Theorem 5 uses r = 1 - 1/n, which is smaller, and the last part of the proof treats 1 - 1/n < r < 1 quoting (5) outside its range 1 < r < (n+1)/n. For n ≥ 2 the constant (n/(n-1))^n ≤ 4 works; n = 1 fails (r = 0, q = z). Corollary 8 survives as stated for all n ≥ 1 and p < ∞: for r < 1 use I(r) ≤ I(1), and take the lower bound from 1 < r < 1 + 1/n.
- **A18 (G) Theorem 5, limit of Q_n.** L^1 is not a dual, so a limit exists only weak-* in M(T); F. and M. Riesz then puts it in H^1. Not mentioned.
- **A19 (G) "The same proof" for p = ∞ (p. 241).** The limit maps into H^∞, where polynomials are not dense. One gets a bounded operator C(T) → H^∞ that is the identity on the disc algebra, and an averaging argument is still needed. Direct route for p = 1 and p = ∞: the rotation average of Q_n is the partial sum operator, whose norm is ≥ c log n.
- **A20 (G) Lemma 7 for p = ∞.** I_∞(r) = ‖q_r‖_∞, not ‖q_r‖_p^p, and I_∞(R) = O(R^n), not O(R^{np}). "Since |q|^p is subharmonic" with p = ∞ should be |q|. The constant should also be said to be independent of r.
- **A21 (G) End of the proof of Theorem 11 (p. 245).** "m'_n ≃ n since Z' is separated" gives only m'_n ≤ Cn. The bound m'_n ≥ n comes from the second M-Z inequality, and it is needed for (6), hence for "(7) automatically".
- **A22 (G) Interpolation in Theorem 13 (p. 246) and Lemma 14 (p. 247).** R_n^{-1} is defined only on a subspace of C^{m_n}, so Riesz-Thorin does not apply. Repair without interpolation: |r(w)| ≤ Σ|r(z_j)||a_n(w̄z_j)||g_j(w)|, Hölder with Σ|g_j|^{p'} ≤ M^{p'}, then integrate using ‖a_n‖_p^p ≤ ‖a_n‖_∞^{p-1}‖a_n‖_1 ≲ 1/n. This also avoids the measurability of w ↦ g_j(w), which the paper does not discuss.
- **A23 (G) Uniformity in Beurling's theorem (p. 246).** That C depends only on ε, R, δ is asserted; it needs a compactness (weak limit) argument. The displayed condition holds only for n ≥ n_0.
- **A24 (G) Reduction to p = 2 after Lemma 14 (p. 248).** n ↦ [n(1+δ)] skips integers (δ = 0.1: 10, 21, 32, 43, ...). The bound for D^-(Z') says nothing about Z(N) for skipped N, and D^-(Z) is a liminf over all N. Repair: show directly that Z(N) is uniformly L² M-Z for P_{[N/(1+δ)]}, for every N.
- **A25 (G) Error term of (18) (p. 249).** The coefficients are ⟨k_j/√n, k_s/√n⟩ = k(z_s,w_j)/n, so the factor must be 1/n², not 1/n. Computed with r = 20: (1/n)Σ = 3.4, 13.6, 54.0, while (1/n²)Σ = 0.0687, 0.0679, 0.0675 for n = 50, 200, 800. This error and (16) cancel each other.
- **A26 (G) Last count (p. 250).** #{w_j ∈ I(t)} is about t/π, not t: I(t) has radius t/n (159 roots for t = 500). With t the conclusion would be density ≥ 1/2, which is false; with t/π one gets exactly 1/(2π).
- **A27 (G) W_I (p. 249).** The kernels k(·,w_j) with w_j^n = 1 are not orthogonal in P_n: the off-diagonal inner products are 1. They are uniformly Riesz (Gram eigenvalues in [1,2]), so ‖κ_j‖ ≃ 1 is true but unproved. With w_j^{n+1} = 1 they are orthogonal. κ_j is the dual basis in W_I, not in P_n.
- **A28 (G) b_n (p. 247)** is undefined when [εn/8] = 0; take a_n = 1 for those finitely many n.
- **A29 (G) Lemma 12.** The points z̃ depend on q, so one must say that the constant in Theorem 9 depends only on p and on C in (6). ε also depends on p.

### Misprints and references
- **A30 (M)** p. 239 "characterization in Theorem 3" should be Theorem 9.
- **A31 (M)** p. 245 "so we cannot apply the Lemma" should be "so we can apply the Lemma" (the TeX is right); "the closest point z* in Z_n" should be in Z'(n); sums over i with summand index j.
- **A32 (M)** p. 246, twice, "D^-(Z) > 1" and "> 1+ε" should be > 1/(2π) and > (1+ε)/(2π). p. 250 "≥ 2π" should be ≥ 1/(2π).
- **A33 (M)** p. 246, constant C missing in the last member of ‖q‖_∞ ≤ C sup|f(λ)| = sup|q(z_i)|; "the inverse R_n" is R_n^{-1}.
- **A34 (M)** p. 244 "1/m_m" should be 1/m_n. p. 248 "polynomials b_n" should be a_n, and "∫|a_n| ≤ n^{-1}" should be ≲. p. 247 g_j^n and g_{n,j} are the same functions, and the sums run to m_{[n(1+δ)]}.
- **A35 (M)** p. 237 ω_{n,j} and w_{n,j} are the same points.
- **A36 (M)** Theorem 4 for 0 < p < 1 is not due to Bernstein and Zygmund (theirs is p ≥ 1); the sharp constant for p < 1 is Arestov's (1981). Only p ≥ 1 is used.
- **A37 (M)** p. 240 "‖p'‖_1 ≃ 1" is used, and proved, only as ≲ 1.
- **A38 (M)** Bibliography: [14] "A 1 weights" should be A_∞ weights; [5] appeared in Canad. J. Math. 59 (2007) (from memory, not checked).
- **A39 (M)** p. 249 |w_j - z_s| ≥ r/n holds for arc length; for the chord it is ≥ 2r/(πn). Harmless.

## Part B. Comparison with NOTEBOOK.md, entry by entry

Checks marked (num) were recomputed in python.

| Entry | Verdict | My verification |
|---|---|---|
| N-01 | agree | (m_n+1)/m_n is in [1,2] when m_n ≥ 1. |
| N-02 | agree | A4. The words "the points are different" matter: m_n ≥ n without distinct points is not enough. Separation gives distinctness for n ≥ 1. |
| N-03 | agree | A30. |
| N-04 | agree | The route by Mahler's inequality works for all p > 0: apply M(P') ≤ nM(P) to P = q + sζz^n, average over ζ to get ∫log⁺(\|q'\|/(ns)) ≤ ∫log⁺(\|q\|/s), then integrate against p²s^{p-1}ds. (num) p = 1/2, 1, 3: ratio < 1 in 300 random cases. Attribution to Arestov 1981: agrees with my memory, not looked up. |
| N-05 | agree | A9. The same index change is in (14), (15) and R_n. |
| N-06 | agree | Boundedness of the kernel sum (num): sup \|Σ_{1≤\|k\|≤n} z^k/k\| = 3.52, 3.68, 3.70 for n = 16, 128, 1024, against Σ1/k = 3.4, 5.4, 7.5; the L¹ mean of the analytic half of the Fejér kernel is 1.53, 2.13, 2.78. Only the second M-Z inequality is used. The entry does not say that the printed sentence "the same proof" for p = ∞ is itself incomplete (A19). |
| N-07 | agree, incomplete | (b) holds: \|q(re^{iθ})\| = r^n\|q*(e^{iθ}/r)\| (num, ratio ≤ 1). (c) holds. Missing: A16, A17 (Theorem 5 uses r = 1-1/n, outside Lemma 7, and r = 0 for n = 1), A20 (slips for p = ∞). |
| N-08 | agree | True also for n = 1. |
| N-09 | agree | A13. (num) m‖q_m²‖ stays bounded for p = 1, 1.5, 3. \|q_m(e^{iθ})-1\| ≤ (m-1)\|θ\|/2. Missing: 1/(N-1) against 1/N in (11), and the index shift of W(m) (A14). |
| N-10 | **(c) dispute in part** | (a), (b) agree; in (b), m'_n ≥ n is already needed for the earlier claim "we have automatically (7)". (c) "we cannot apply the Lemma" is presented as the paper's view, improved by the formalization. It is a misprint of the PDF: the TeX (l. 576) has "so we can apply the Lemma", and the next display does apply it. Kind T, not S. |
| N-11 | agree, **incomplete** | The counterexample is right: m_n = n, separated, not M-Z, and ℤ+c is a uniqueness set because the integers are equidistributed modulo 2πN. "The frequencies should at least be in πℚ" can be read as a repair. It is not one: see C1. |
| N-12 | agree | A2. The two kinds must have no common limits. |
| N-13 | agree | A3. "For small n it fails" means that it can fail (it does when Z(0) has one point). |
| N-14 | **dispute "then C_p = 1"** | With \|z-z*\| the chord, as printed, C_p = 1 is false: on a short arc take q' = a Taylor polynomial of 1/z at 1; \|q(b)-q(a)\| is then close to the arc length. (num) degree 5, half-angle 0.1: \|q(b)-q(a)\| exceeds max\|q'\|·\|b-a\| by 0.17 %; half-angle 0.03: by 0.015 %. Correct: C_p = 1 with arc length, C_p = (π/2)^p with the chord. Blueprint M05 has it right. The paper's inequality with C_p is therefore correct as printed. |
| N-15 | agree | A32, A33. |
| N-16 | agree | The simplification is correct; for exponents s > p in Lemma 14 one more Hölder step is needed, with Σ_j\|c_n(z_j z̄)\|^p ≲ 1. |
| N-17 | agree | Jensen is enough: zeros of density ≥ 1+ε give ∫n(t)/t dt ≥ 2(1+ε)r - O(1), against (π r/2π)∫\|sin θ\|dθ = 2r. Add that the displayed hypothesis holds only for n ≥ n_0. |
| N-18 | agree | Also "≤ n^{-1}" should be ≲, and g_j^n = g_{n,j}. |
| N-19 | agree | A24. For δ = 0.1 the skipped generations are 10, 21, 32, 43, ... |
| N-20 | **dispute the parenthesis** | The conclusion (factor 1/n in (16), 1/n² on p. 249) is right (num). "Both sides for the roots of unity ≃ n²/R and ≃ n/R" is wrong for the natural orders: for order n the left side is 0 (p_n vanishes there), and for order n+1 it is ~ n, since \|p_n\| = 1. It is ≃ n²/R for order 2n. (num, n = 100, R = 10) 0, 98, 992, right side 62.8. Say "roots of unity of order 2n". |
| N-21 | agree | With order n the kernels are still uniformly Riesz (Gram eigenvalues in [1,2]), so the paper's claim ‖κ_j‖ ≃ 1 is true. |
| N-22 | agree | It is more than a misprint: with t the argument would "prove" density ≥ 1/2. Better kind E or C. |
| N-23 | agree | A32. |
| N-24 | agree | g = f·Σ±1/(z-λ) is in the Bernstein class, tends to 0 at infinity, and equals ±f'(λ) on F and 0 on the rest of Λ. The step ΣΛ1/\|x-λ\| = ∞ needs Λ relatively dense (or of positive density); say so. |
| N-25 | agree | A6. |

**Status words.** N-11 says that the corrected Theorem 19 "is proved here (`theorem19`)", and other entries cite `theorem13_printed_false`, `theorem19_printed_false`, `corollary20`, `corollary20_rescale` and `isMZ_iff_isMZPrinted` as results. When I read the files, all ten theorems of `Main.lean` were `sorry` and 16 of the 17 modules contained `sorry`. These sentences are plans for now and must not be published before the proofs are done.

**Literature.** The notebook makes no priority claim beyond N-04 (Arestov, Mahler) and N-24 (Beurling's use of balayage), which agree with my memory. I did not consult the sources. I also could not check the paper's own claims: open question (II) of [11], the relation to [18], [14, Theorem 4.2], [8, Theorem 2.16], and the exact form of Theorem 21 in [21].

## Part C. New findings, not in the notebook

- **C1 (F) The πℚ version of Theorem 19 is also false,** even with m_n ≥ n, separation and subsequences. Let Λ(n) have spacing √2 on a stretch of length ~ √n and spacing 1/2 elsewhere (computed counts: 25, 114, 483, 1990, 8075 points for n = 16, 64, 256, 1024, 4096; for the remaining n take any n+1 distinct, uniformly separated points). Every weak limit contains a half line of √2ℤ + c or of ½ℤ + c. For f almost periodic with spectrum in πℚ ∩ [-π,π], the Bohr coefficients are means over that half line: aliasing on √2ℤ needs a difference in √2πℤ, on ½ℤ a difference in 4πℤ, and neither occurs for distinct frequencies. So f = 0 and every Λ in W(Z) is a uniqueness set. But D^-(Z) ≤ 1/(2π√2) < 1/(2π), so Z is not M-Z by Theorem 13. I do not know whether the version with all real frequencies in [-π,π] is true.
- **C2 (H)** Theorem 19 needs "separated" in its statement (A2). The Lean statement has it; the notebook does not mention it.
- **C3 (H)** Theorem 11 and Lemma 12 for p = ∞ are not covered by the printed proofs, and p. 239 calls Theorem 15 a full characterization although it is only for separated families (A10, A11).
- **C4 (H)** Remark after Theorem 13: [n(1+ε)] = n for n < 1/ε, and then the inequality fails; the last sentence should be about the (n+1)-th roots (A12).
- **C5 (G)** Theorem 5: radius 1-1/n outside Lemma 7, coincident nodes for n = 1 (A16, A17).
- **C6 (G)** "The same proof" for p = ∞ is incomplete, because polynomials are not dense in H^∞ (A19).
- **C7 (G)** Lemma 7, p = ∞: I_∞ = ‖q_r‖_∞, O(R^n), and |q| in place of |q|^p (A20).
- **C8 (G)** Theorem 9: number of discs up to an absolute factor (A15); 1/(N-1) against 1/N and the index of W(m) (A14).
- **C9 (G)** p. 246: the density condition on Λ(n) holds only for n ≥ n_0 (A23); b_n undefined for εn < 8 (A28).
- **C10 (H)** Definition 1 does not say that C_p is independent of n (A8).
- **C11 (M)** p. 245 "cannot apply" is a misprint of the PDF only (A31); affiliation "Anàlis i"; ω/w (A35); [14] "A 1" for A_∞ (A38).

Correction to Part A: the √2 example in A1 has fewer than n+1 points, so it is excluded once N-02's hypothesis is added; C1 replaces it.
