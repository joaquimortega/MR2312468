# Blueprint — MR2312468, *Marcinkiewicz-Zygmund inequalities*

J. Ortega-Cerdà, J. Saludes, J. Approx. Theory 145 (2007), 237–252. The PDF of the journal is the authoritative source.

## 1. What is formalized
| Paper | Status | Module |
|---|---|---|
| (1), the classical inequalities, `1<p<∞` (quoted) | proved, with M. Riesz's theorem | M07, M08 |
| Definition 1; "of course `m_n ≥ n`" | definitions; proved | Defs, M01 |
| Example 2 | proved | M08 |
| Proposition 3 | proved | M09 |
| Theorem 4 (quoted), all `0<p≤∞`, constant `n` | proved | M02 |
| Theorem 5, and the remark for `p=∞` | proved, by a shorter route | M06 |
| Lemma 6 (quoted), Lemma 7, Corollary 8 | proved | M03 |
| Theorem 9 | proved; the printed proof of the converse fails for `p=1` | M04 |
| Lemma 12, Theorem 11 | proved | M05 |
| Lemma 14 | proved, for all exponents | M10 |
| Theorem 13 | proved, with the missing hypothesis `m_n ≥ n` | M10, M11, M14, M15 |
| Remark after Theorem 13 (roots of unity) | proved | M15 |
| Theorem 15, Corollary 20 | proved, corrected | M13, M14, M15 |
| Definitions 16–18, Theorem 19 | proved, corrected; false as printed | M12–M15 |
| Section 3: Theorem 21 (Seip, quoted) and the comments on Toeplitz operators | **not formalized** | – |

No result of the literature is assumed.

## 2. Conventions
`Defs.lean` imports only Mathlib. Generations are indexed families (repetitions allowed). `circlePow p f = ∫₀^{2π}|f(e^{iθ})|^p dθ`.
Discrete norms are divided by `m_n+1` (N-01). `C` denotes constants that may change; every statement says on what they depend.
`e(t) = Circle.exp t`.

## 3. Modules
| | File | Content | Depends on |
|---|---|---|---|
| M01 | `Basic` | rotations, arcs, one generation, the localizer `a` | Defs |
| M02 | `Bernstein` | Theorem 4 | M01 |
| M03 | `Hardy` | Lemmas 6, 7, Corollary 8 | M01 |
| M04 | `PlancherelPolya` | Theorem 9 | M03 |
| M05 | `Perturbation` | Lemma 12, Theorem 11 | M02, M04 |
| M06 | `NoMinimal` | Theorem 5 | M01 |
| M07 | `Riesz` | M. Riesz's theorem | M01 |
| M08 | `Classical` | (1), Example 2 | M04, M07 |
| M09 | `Approximation` | Proposition 3 | M01 |
| M10 | `Localization` | change of exponent, Lemma 14 | M04 |
| M11 | `Density` | `RevIneq 2 κ ⟹ D⁻ ≥ κ/2π` | M10 |
| M12 | `WeakLimits` | Definition 16, compactness | M01 |
| M13 | `Transfer` | MZ for `L^∞` ⟹ weak limits are uniqueness sets | M12 |
| M14 | `JensenUniqueness`, `Compactness` | weak limits are uniqueness sets ⟹ second inequality for degrees `κn`, `κ>1` | M10, M13 |
| M15 | `Main` | Theorems 13, 15, 19, Corollary 20, counterexamples | all |

## 4. Structure of the main proofs
Write `Rev(p,κ)` for the second inequality in `L^p`, for degrees at most `κn` in the generation `n`. For `𝒵` separated:
* (A) all `Λ ∈ W(𝒵)` are uniqueness sets of the Bernstein class and `m_n ≥ n` ⟹ `Rev(∞,κ)` for some `κ>1` (M14, normal families);
* (B) `𝒵` MZ for `L^∞` ⟹ all `Λ ∈ W(𝒵)` are uniqueness sets (M13);
* (C) `D⁻(𝒵) > 1/2π` ⟹ all `Λ ∈ W(𝒵)` are uniqueness sets (M14, Jensen);
* (D) `Rev(p,κ) ⟹ Rev(s,κ')` for all `s`, `κ'<κ` (M10, multiplication by a localizer; no duality, no interpolation of operators);
* (E) `Rev(2,κ) ⟹ D⁻(𝒵) ≥ κ/2π` (M11, Ramanathan–Steger).

Theorem 13: C, A, D for the sufficiency; D, E for the necessity. Theorem 15: ⟸ is Theorem 13; ⟹ is B, A, D, E. Theorem 19: B and A. Corollary 20: B, A.
