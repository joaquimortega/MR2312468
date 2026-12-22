# Formalization of Ortega-Cerdà and Saludes, *Marcinkiewicz–Zygmund inequalities* (2007)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, J. Saludes, *Marcinkiewicz–Zygmund inequalities*, J. Approx. Theory **145** (2007), 237–252. [doi:10.1016/j.jat.2006.09.001](https://doi.org/10.1016/j.jat.2006.09.001). MR2312468.

Page numbers are those of the journal. The formalization was directed by one of the authors.

A triangular family of points `𝒵(n) = {z_{n,0}, …, z_{n,m_n}}` of the unit circle is a *Marcinkiewicz–Zygmund family* for `L^p` if the discrete `L^p` norm on `𝒵(n)` and the `L^p` norm on the circle are
comparable for all the polynomials of degree at most `n`, with constants that do not depend on `n`. The paper describes these families by a density.

## What is proved

| Paper | Status | Lean (namespace `MZ`) |
|---|---|---|
| (1), the classical inequalities, `1 < p < ∞` (quoted in the paper) | proved, including the theorem of M. Riesz that it needs | `isMZ_rootsFamily_of_le` |
| **Example 2** | proved | `example2` |
| **Proposition 3**, uniform approximation | proved | `proposition3` |
| **Theorem 4**, Bernstein's inequality for all `0 < p ≤ ∞`, constant `n` (quoted) | proved | `theorem4`, `theorem4_sup` |
| **Theorem 5**: no minimal families for `p = 1`, and the remark for `p = ∞` | proved | `theorem5`, `theorem5_sup` |
| **Lemma 6** (Hardy, quoted), **Lemma 7**, **Corollary 8** | proved | `lemma6_monotoneOn`, `lemma6_logConvex`, `lemma7`, `lemma7_sup`, `corollary8` |
| **Theorem 9**, the first inequality (Plancherel–Pólya) | proved | `theorem9` |
| **Theorem 11**, **Lemma 12**, **Lemma 14** | proved, for all `1 ≤ p ≤ ∞` | `theorem11`, `lemma12`, `lemma14` |
| **Theorem 13**: `D⁻(𝒵) > 1/2π` is sufficient and `D⁻(𝒵) ≥ 1/2π` is necessary | proved, with the condition `m_n ≥ n` in the sufficiency | `theorem13_sufficiency`, `theorem13_necessity` |
| Remark after Theorem 13 (question of Lubinsky, `p = 1`) | proved | `isMZ_rootsFamily` |
| **Theorem 15**: characterization for `p = ∞` | proved, with the condition `m_n ≥ n` | `theorem15` |
| **Theorem 19**: characterization by weak limits | proved in a corrected form | `theorem19` |
| **Corollary 20** | proved in a corrected form | `corollary20`, `corollary20_rescale` |
| **Section 3**: **Theorem 21** (Seip, quoted; not used in the paper), comments on Toeplitz operators | **not formalized** | – |

**No result of the literature is assumed**: no statement has a hypothesis that stands for a quoted theorem. In particular Beurling's theorem on sampling in the Bernstein class is not used; the
part that is needed follows from Jensen's formula and a compactness argument.

**Theorem 21 is left out** because its proof is very heavy with the present libraries: it needs Nehari's theorem, the inner–outer factorization in the disc, infinite Blaschke products and the
interpolation theorem in `H²`, and we found none of them in Mathlib or Tau Ceti (search by keyword, December 2026). Nothing in the paper is deduced from it.

All definitions used in these statements are in [`MarcinkiewiczZygmund/Defs.lean`](MarcinkiewiczZygmund/Defs.lean), which imports only Mathlib.

**Vendored code** ([`VENDORED.md`](VENDORED.md)): two files come from the formalization of *Densities and harmonic measure* (MR2277823).

## What the formalization found

[`NOTEBOOK.md`](NOTEBOOK.md) has 33 entries. The main ones:

- **Theorem 19 is false as printed** (N-11, `theorem19_printed_false`): the space `ℱ` of Definition 18 is too small. With the whole Bernstein class it is true.
- **Theorems 13 and 15 need `m_n ≥ n`** (N-02, `theorem13_printed_false`): the density does not see a finite number of generations.
- **Corollary 20** holds for `p = ∞` and large `n` only (N-13, `corollary20_printed_false`).
- **The proof of Theorem 9 does not cover `p = 1`** (N-09): it uses that the roots of unity are a Marcinkiewicz–Zygmund family. The square of the test polynomial repairs it.

**The proofs** follow the paper, except where its argument has a gap or the paper only quotes the result. The main differences: Theorem 5 is proved by averaging the interpolation operators over the
rotations (N-06); Theorem 13 for `p < ∞` uses the auxiliary polynomials of the paper, but neither duality nor interpolation of operators (N-16); Theorem 19 has a direct proof (N-24); Theorem 4 is
proved from Mahler's inequality (N-04). The table in `NOTEBOOK.md`, "How the formalized proofs compare with those of the paper", has the complete list.

A corrected version of the paper is [`fixed/marcinkiewicz_zygmund_fixed.pdf`](fixed/marcinkiewicz_zygmund_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The 26 theorems of [`comparator/statements.lean`](comparator/statements.lean) are accepted by
[comparator](https://github.com/leanprover/comparator) against the self-contained file [`MZChallenge.lean`](MZChallenge.lean) (see [`comparator/README.md`](comparator/README.md)).
The library (about 8400 lines, 18 files) builds without warnings with the Mathlib standard linter set, and `#lint` reports no error; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Jensen's formula, Montel's theorem, subharmonic functions, a Phragmén–Lindelöf theorem).

```sh
lake exe cache get
lake build MarcinkiewiczZygmund   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `MarcinkiewiczZygmund/` | the formalization, one file per module (`blueprint/README.md`, §3) |
| `MZChallenge.lean`, `MZSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design, one detailed proof document per module, quality pass |
| `reviews/` | independent reviews: paper audit (rv0), scaffold (rv1, rv2) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |
