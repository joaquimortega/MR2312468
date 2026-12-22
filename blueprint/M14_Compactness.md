# M14 — `JensenUniqueness.lean`, `Compactness.lean`
Depends on: M10, M13.
## `eq_zero_of_forall_perturbed_lattice`
Copied from MR2277823 (`Bernstein.lean` up to this theorem, with `Holomorphic.sum_log_add_le_circleAverage`), Jensen's formula. Keep the attribution.

## `exists_revIneq_of_forall_isUniquenessSet`
Suppose not. For each `k≥1` the statement fails with `κ=1+1/k`, `C=k`: there are `n_k`, `q_k`, `deg q_k ≤ (1+1/k)n_k`, and `w_k` with `|q_k(w_k)|>k max_j|q_k(z_{n_k,j})|`. Normalize: `sup_𝕋|q_k|=1=|q_k(w_k)|` (compactness of the circle), `max_j|q_k(z_{n_k,j})| ≤ 1/k`.
**`n_k→∞`.** If not, some value `n` is taken infinitely often. For those `k` with `n/k<1`, `deg q_k ≤ n`. For `n≥1` the points of `𝒵(n)` are different and `m_n≥n`, so `1 ≤ C_n max_j|q_k| ≤ C_n/k` (`exists_forall_norm_eval_le_of_injective`), false for large `k`. For `n=0`, `q_k` is a constant of modulus `1`, false for `k≥2`. So a subsequence of `n_k` is strictly increasing.
**Limit.** `w_k=e(2πτ_k/n_k)`, `N_k=deg q_k`, `f_k(w)=q_k(w_ke^{2πiw/n_k})e^{-πiN_kw/n_k}`. From `|q(z)| ≤ max(1,|z|^N)` (`sup_𝕋|q|≤1`, degree `≤N`; maximum principle for `q` and its reflection), `|f_k(w)| ≤ e^{πN_k|Im w|/n_k} ≤ e^{π(1+1/k)|Im w|}`. Montel: a subsequence converges locally uniformly to an entire `f`, `|f(w)| ≤ e^{π|Im w|}`, `|f(0)|=1`. By `exists_subseq_weaklyConverges` a further subsequence of `S_k=Λ(n_k)-τ_k` converges weakly to a set `Λ`, so `𝒵.IsWeakLimit Λ`. For `t∈Λ` there are `t_k∈S_k`, `t_k→t`; `|f_k(t_k)|=|q_k(e(2π(τ_k+t_k)/n_k))| ≤ 1/k`, so `f(t)=0`. By hypothesis `f=0`, against `|f(0)|=1`.

## `isUniquenessSet_of_lt_lowerDensity`
There are `R>0`, `a>1/2π` and `n₀` with `arcCount n x (R/n) ≥ aR` for all `n≥n₀`, `x∈[0,2π]` (definition of `liminf`: `eventually_lt_of_lt_liminf` twice), so for all real `x` by periodicity (`arcCard_add_two_pi`); we may take `R/n₀<2π`. In terms of `Λ(n)`: `t∈Λ(n)∩(y,y+R')`, `R'=R/2π`, corresponds to `2πt/n∈(2πy/n,2πy/n+R/n)`. So every open interval of length `R'` contains at least `ν:=⌈aR⌉` points of `Λ(n)`, and so of its translates (different `j` give different `t`), and `ν/R' ≥ 2πa>1`.
Let `Λ` be a weak limit and `R''>R'` with `ν/R''>1`. **Every closed interval `[y,y+R'']` contains at least `ν` points of `Λ`**: let `η=(R''-R')/2`; for `k` large the open interval `(y+η,y+η+R')` contains `ν` points of `S_k`, which are `δ`-separated; each has a point of `Λ` within `ε<min(η,δ/3)`; these are different and lie in `[y,y+R'']`. Take `R'''>R''` with `D=ν/R'''>1`; the intervals `[iR''',iR'''+R'']`, `i∈ℤ`, are disjoint. Define `γ:ℤ→ℝ`, `γ(iν+r)` = the `r`-th chosen point in the interval `i`, `0≤r<ν`: injective, `|γ(k)-k/D| ≤ R'''`. If `f` is of the Bernstein class and `f=0` on `Λ`, apply `eq_zero_of_forall_perturbed_lattice` with `t=1<D` and `MemBernstein.norm_le`.

## Implementation notes
* `n_k → ∞` is `tendsto_atTop_of_counterexamples`. The bounds `|q(z)| ≤ max(1,|z|^N)` are those of M01.
* The zeros of the limit are found by a direct `ε`-estimate, without choosing a sequence `t_k → t`.
* Density: the windows are first described in `Λ(n)` (`exists_window_lift`), then passed to the weak limit (`exists_window_of_isWeakLimit`), and the lattice is built in `exists_perturbed_lattice`.
