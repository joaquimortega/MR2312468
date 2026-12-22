# M15 — `Main.lean`
Depends on: all.
* `theorem13_sufficiency`: (C) `isUniquenessSet_of_lt_lowerDensity`, (A) `exists_revIneq_of_forall_isUniquenessSet` give `Rev(∞,κ)`, `κ>1`; (D) `RevIneq.exists_of_lt` with `κ'=1` (for `p=∞`, monotonicity in `κ`, or also D); `isMZ_iff`.
* `theorem13_necessity`: `isMZ_iff` gives `Rev(p,1)`; for `κ<1`, (D) gives `Rev(2,κ)`, (E) `D⁻≥κ/2π`; `κ→1`. The paper applies the case `p=2` to `𝒵'(n)=𝒵([n(1+δ)])`, which controls only the generations of the form `[n(1+δ)]` of `𝒵` (NOTEBOOK).
* `theorem15`: (⇐) Theorem 13. (⇒) `IsMZ.le_m`; (B), (A): `Rev(∞,κ)`, `κ>1`; (D) to `Rev(2,κ')`, `1<κ'<κ`; (E): `D⁻≥κ'/2π>1/2π`.
* `theorem19`: (⇒) `IsMZ.le_m`, (B). (⇐) (A), monotone in `κ`, `isMZ_iff`.
* `corollary20`: Theorem 11 gives a separated MZ subfamily `𝒵'`; (B), (A) for `𝒵'`: `Rev(∞,1+ε)`; the maximum over `𝒵'(n)` is at most the one over `𝒵(n)`.
* `corollary20_rescale`: with `ε₀` from `corollary20`, choose `ε` with `(1-ε)(1+ε₀)>1`, for instance `ε=ε₀/(2(1+ε₀))`. `N=⌊n(1-ε)⌋ ≥ n(1-ε)-1`, so `(1+ε₀)N ≥ n` for large `n`.
* `isMZ_rootsFamily`: separated: `|e(2πj/N)-e(2πk/N)| ≥ (2/π)(2π/N)=4/N`, `N=M_n+1 ≤ (C+1)n`. `m_n=M_n≥n`. Density: an open arc of length `L≤2π` contains at least `NL/2π-1` of the `N` roots; `L=R/n`: `≥(1+ε)R/2π-1`. So `D⁻≥(1+ε)/2π` (auxiliary lemma of M11). Theorem 13.
* Two private lemmas for this and the next item: (i) `(∀ n ≥ 1, M n ≤ C n) → (rootsFamily M).IsSeparated`; (ii) `0<ε`, `(∀ᶠ n, (1+ε)n ≤ M n) → ofReal ((1+ε)/2π) ≤ (rootsFamily M).lowerDensity`.
* `theorem13_printed_false`: `rootsFamily M`, `M n = if n ≤ 2 then 1 else 2n`. Separated, `D⁻≥2/2π`, `m_n≥1`. Not MZ: `m_2=1<2` (`IsMZ.le_m`).
* `corollary20_printed_false` (proof already in the file): `𝒵=rootsFamily (2n)`. MZ by `isMZ_rootsFamily`. `𝒵'(1)=𝒵(⌊1-ε⌋)=𝒵(0)` has one point, against `IsMZ.le_m`.
* `theorem19_printed_false`: `m_n=n`; for `n≥1`, `𝒵(n)` = the `n` roots of unity of order `n` and the point `e(π/n)`; `𝒵(0)={1}`. Separated (distances `≥(2/π)(π/n)=2/n`). `m_n=n`, so not MZ for `p=∞` (`theorem5_sup`).
  `Λ(n)⊃ℤ`. If `Λ` is a weak limit of `Λ(n_k)-τ_k`, pass to a subsequence with `fract(-τ_k)→c`; for `i∈ℤ` there are points of `S_k` converging to `i+c`, so `i+c∈\overline{Λ}=Λ` (`Λ` is separated by `WeaklyConverges.separated`, so closed; only `n≥1` are uniformly separated, `φ(k)≥1` for `k≥1`). So `Λ⊃ℤ+c`.
  **`ℤ+c` is a uniqueness set for `printedF`**: let `f∈printedF`, `f=0` on `ℤ+c`, `ε>0`, `g(x)=∑_{r∈s}a_re^{irx}` with `|f-g|≤ε` on `ℝ`. Let `Q` be a common denominator of the `r∈s`: `g(x)=G(e^{ix/Q})`, `G` a Laurent polynomial. `|g(k+c)| ≤ ε` for `k∈ℤ`. The points `e^{ik/Q}`, `k∈ℤ`, are dense in the circle because `1/(2πQ)` is irrational (`irrational_pi`; `AddCircle.denseRange_zsmul_coe_iff` with `a=1/Q`, `p=2π`; `Irrational.natCast_mul`, `Irrational.inv`). By continuity `|G|≤ε` on the circle, so `|g|≤ε` on `ℝ`, `|f|≤2ε` on `ℝ`. So `f=0` on `ℝ` and `f=0`.
  (Frequencies in `πℚ` do not repair the theorem either: NOTEBOOK, N-11.)
