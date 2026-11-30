-- Prove2me | Theorems.hex_f4.hex_95.Thm_CollectiveTreeExploration_Async_Aux_lemma_3_11
-- name    : CollectiveTreeExploration.Async.Aux.lemma_3_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:16:22.573304+00:00
-- url     : https://prove2.me/theorems/f495541d-ad5f-4aa6-b3fe-b97c623b927d
-- title:
--   Lemma 3.11: movement of the fractional minimizer in a leaf deletion
-- statement:
--   Let $T$ be a tree of the continuous tree-mining game: a finite rooted tree with positive edge lengths $d_u$ in which every non-root internal vertex has at least two children. Fix $k\ge 2$, put $\varepsilon=\log(4/3)/\log(2k)$ and $p=1+\varepsilon$, and let $y(t^-)$ be the minimizer of the multiscale power regularizer
--
--   $$\Phi_T(y)=\sum_{u\ne r} d_u\,y_u^{p},\qquad y_u=\sum_{\ell\in L_u}y_\ell,$$
--
--   over fractional configurations of total mass $k$. Let $l\ne r$ be a leaf such that $T$ has at least one other leaf, and let $y(t^+)$ be the minimizer for the tree $T^+$ obtained by deleting $l$ (the parent $p_l$ is suppressed when it is not the root and is left with a single child, the two edges being merged). Assume that
--
--   $$y_l(t^-)=\tfrac12\qquad\text{and}\qquad y_\ell(t^-)\ge\tfrac12\ \text{ for every other leaf }\ell .$$
--
--   Then the optimal transport distance in the metric of $T$ satisfies
--
--   $$\mathrm{OT}_d\big(y(t^-),y(t^+)\big)=\sum_{u\ne r}d_u\,\big|y_u(t^-)-y_u(t^+)\big|\ \le\ 4\,d_l\,\big(\log(2k)+1\big).$$
--
--   Together with Lemma 3.10 ($\Delta\Phi\ge\varepsilon d_l y_l^p$) this shows that the potential argument (Deletion Eq.) of Proposition 3.3 survives leaf deletions.
--
--   **Formalization Note** The subtree masses of $y(t^+)$ are computed in $T$ (it vanishes at $l$), and $d$ is the edge-length function of $T$.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, p.12 Lemma 3.11, eq. (12) (proof pp.12–13, eq. (13))

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer

namespace CollectiveTreeExploration.Async.Aux

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- **Lemma 3.11** (upper bound on the movement, p.12). In the deletion of a leaf `l` with
`y_l = 1/2` (and `y_ℓ ≥ 1/2` at every other leaf), `OT_d(y(t⁻), y(t⁺)) ≤ 4 d_l (log(2k) + 1)` (12). -/
theorem lemma_3_11 (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ)
    (hl : l ∈ T.leaves) (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l)
    (hyl : T.fracMin k l = 1 / 2)
    (hy0 : ∀ ℓ ∈ T.leaves, ℓ ≠ l → (1 / 2 : ℝ) ≤ T.fracMin k ℓ) :
    T.OT (T.fracMin k) ((T.delete l).fracMin k) ≤
      4 * T.len l * (Real.log (2 * (k : ℝ)) + 1) := by sorry

end CollectiveTreeExploration.Async.Aux
