# M12 — `WeakLimits.lean` (Definitions 16, 17)
Depends on: M01.
## `weaklyConverges_iff`
(⇒) Given `A`, `ε`; let `I=[-(|A|+1),|A|+1]`, `ε'=min(ε,1/2)`. When `d_H<ε'`: a point `x∈S_k`, `|x|≤A`, is in the first set; there is `y` in the second with `|x-y|<ε'` (`Metric.exists_dist_lt_of_hausdorffDist_lt`; `hausdorffEDist ≠ ⊤` for bounded nonempty sets, `Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded`); `y` is not an end point, as `|x-(±(|A|+1))| ≥ 1`. So `y∈Λ`. Symmetric.
(⇐) Given `a<b`, `ε>0`, `A=max(|a|,|b|)`. For `x∈[a,b]∩S_k` there is `y∈Λ`, `|x-y|<ε`; if `y∈[a,b]` good; if not, an end point lies between `x` and `y`, at distance `<ε` from `x`. The end points belong to both sets. So `d_H ≤ ε` (`Metric.hausdorffDist_le_of_mem_dist`). No closedness is needed.
## `WeaklyConverges.separated`
`x≠y∈Λ`, `|x|,|y|≤A`. For `ε<|x-y|/2` there are `x',y'∈S_k` within `ε`, so `x'≠y'`, `δ ≤ |x'-y'| ≤ |x-y|+2ε`. Let `ε→0`. (Only large `k` are used.)
## `exists_subseq_weaklyConverges`
`d_k(x)=min(1,infDist x S_k)`, with `d_k=1` if `S_k=∅` (Mathlib's `infDist x ∅ = 0`; use `Metric.infEDist` and `min 1`, `toReal`). `d_k` is `1`-Lipschitz with values in `[0,1]`. By compactness of `[0,1]^ℚ` (`IsCompact.tendsto_subseq` in the metrizable space `ℚ → ℝ`) a subsequence converges at all rationals, hence at every real by the Lipschitz bound, to a `1`-Lipschitz `d`, and locally uniformly. `Λ={d=0}`, closed. Check `weaklyConverges_iff`: let `A`, `ε<1`.
* If `y∈Λ`, `|y|≤A`: `d_k(y) → 0` uniformly on `[-A,A]∩Λ` (cover `[-A,A]` by finitely many intervals of length `ε/4` with centres `c_i`; for `k` large `|d_k(c_i)-d(c_i)|<ε/4` for all `i`, so `|d_k-d|<ε` on `[-A,A]`), so `S_k` has a point within `ε`.
* If the first property fails, there are infinitely many `k` and `x_k∈S_k`, `|x_k|≤A`, with no point of `Λ` within `ε`. A subsequence `x_k→x`; `d(x) ≤ |d(x)-d_k(x)|+|x-x_k|+d_k(x_k) → 0`, so `x∈Λ`, a contradiction.
## `exists_lift_separated`
`x,y∈Λ(n)`, `x≠y`, with indices `j`, `k`. If `j=k`: `e(2πx/n)=e(2πy/n)`, so `x-y∈nℤ`, `|x-y|≥n≥1`. If `j≠k`: `ε/n ≤ |z_j-z_k| ≤ 2π|x-y|/n`. `δ=min(1,ε/2π)`.

## Implementation notes
* In `exists_subseq_weaklyConverges` the truncated distance is `min 1 (infEDist x (S k))`, so that the empty set is at distance `1`; the limit is extracted at the rationals and extended by the Lipschitz bound.
