# M09 — `Approximation.lean` (Proposition 3)
Depends on: M01.
1. **`𝒵(2n)` for trigonometric polynomials.** If `u` is one of degree `≤n`, `u(z)=∑_{|k|≤n}c_kz^k`, then `q(z)=∑_{l=0}^{2n}c_{l-n}z^l=z^nu(z)` on the circle, degree `≤2n`, `|q|=|u|`. So `sup_𝕋|u| ≤ C max_j|u(z_{2n,j})|`.
2. **Weierstrass.** For every `η>0` there are `N` and trigonometric polynomials `v_n`, `n≥N`, of degree `≤n`, with `sup|v_n-f| ≤ η`: density of trigonometric polynomials in `C(𝕋)` (`exists_isTrigPoly_norm_sub_le`, M01); a polynomial of degree `≤N` has degree `≤n` for `n≥N` (extend `c` by `0`: define `c k` as `0` outside `[-N,N]`).
3. For `n≥N`: `u_n-v_n` is a trigonometric polynomial of degree `≤n`, and `sup|u_n-v_n| ≤ C max_j|u_n-v_n|(z_{2n,j}) ≤ C(max_j|u_n-f|+max_j|f-v_n|) ≤ 2C max_j|v_n-f| ≤ 2Cη`, by minimality. So `sup|u_n-f| ≤ (2C+1)η`.

## Implementation notes
* As planned. The three facts on trigonometric polynomials (`IsTrigPoly.mono`, `.sub`, `.exists_polynomial`) are private lemmas of the module.
