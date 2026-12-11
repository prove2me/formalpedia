-- Prove2me | Theorems.hex_e4.hex_e7.Thm_SharedBregman20261210_restricted_path_unique_interior
-- name    : SharedBregman20261210.restricted_path_unique_interior
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T20:42:55.301161+00:00
-- url     : https://prove2.me/theorems/e4e73a66-0938-54c8-893a-eebb6561d5d5
-- title:
--   Each of the four Bregman paths has a unique interior design for entropy mixtures
-- statement:
--   For every finite positive mixture of entropy loss curvatures with scales strictly between zero and one and every entropy penalty weight $\lambda>0$, the arithmetic, power, geometric and harmonic paths each have a unique joint optimum over shape $c\in[0,1]$ and amplitude $p>0$. The optimal shape is strictly interior, so the path's optimal design strictly improves on both endpoints with their own best amplitudes.
--
--   ## Proof by ordered curvature ratios
--
--   Use $u=t^2$, $S(u)=(1-u)A(u)$ and $K_c(u)=(1-u)k_c(u)$. The signed error is $(pK_c-S)/(pK_c+\lambda)$. The mixture is strictly increasing in its unscaled form $A$, while $S$ is strictly decreasing to zero. The rate is lower semicontinuous in $(c,p)$ as a supremum of continuous functions at fixed $u<1$. The entropy endpoint gives a test rate $R_E=A(0)/(A(0)+2\lambda)$ at $p_E=A(0)/2$. The constraint at $u=0$ then traps all designs with rate at most $R_E$ in a compact amplitude interval bounded away from zero. Compactness of $0\le c\le1$ gives an optimum.
--
--   The key property of each path is that $k_{c_2}/k_{c_1}$ strictly increases in $u$ when $c_2>c_1$. In the arithmetic path the logarithmic sensitivity in $c$ is $q/(1+cq)$, where $q=u/(1-u)$. In the harmonic path it is $u/(1-cu)$, and in the geometric path it is $-\log(1-u)$. In the power path, write $k_c=(1-u)^{-c/2}\cosh(c\operatorname{arctanh}\sqrt u)$. Its sensitivity is $-\tfrac12\log(1-u)+z\tanh(cz)$ with $z=\operatorname{arctanh}\sqrt u$. These expressions strictly increase in $u$. For the arithmetic path at $c>0$, the scaled curvature and its logarithmic sensitivity extend to $u=1$, with limiting sensitivity $1/c$.
--
--   The best amplitude at $c=0$ balances the positive and negative extrema. The positive active states precede the negative ones because $p-A(u)$ strictly decreases. Increasing $c$ a little while holding the curvature fixed at a state between the two active sets lowers the curvature on the positive active set and raises it on the negative set. The signed error increases strictly with curvature at each active state. The scaled profiles extend continuously to $u=1$ near $c=0$, so both extrema improve for a sufficiently small change.
--
--   At $c=1$, the signed error at $p_E$ increases strictly from $-R_E$ at the center to the limit $R_E$ at $u=1$. Decrease $c$ and hold the curvature fixed at some $u_0\in(0,1)$ by increasing $p$. This raises the center error and lowers the signed error above $u_0$. The new boundary limit is zero for the power, geometric and harmonic paths. For the arithmetic path use that $(1-c)(1-u)+c$ is strictly decreasing in $u$. The positive maximum improves by continuity on $[u_0,1]$ and continuity in the parameters on $[0,u_0]$. For the negative maximum, use the strict gain at the center, compactness away from the boundary, and the uniform lower bound $-S(u)/\lambda$ near $u=1$. Both endpoints are thereby excluded.
--
--   At a positive-rate interior optimum both signs are active. If the active sets have no three alternating states, the two signs occupy separated sets. A small change in $c$ in the appropriate direction, with $p$ adjusted at a separating state, strictly improves all active errors by the same ordered-ratio argument. This contradicts optimality. Local continuity at $u=1$ holds for interior shapes, including the arithmetic boundary limit. At the resulting three alternating states, a co-optimal design would have to move the curvature alternately weakly below, above and below the incumbent, or in the opposite order. A strictly monotone ratio of the two designs cannot do so. With equal shapes a constant amplitude ratio must be one. If the optimal rate is zero, equality of the curvature profiles fixes $p$ at the center and then $c$ by strict shape ordering at any positive radius. This also gives uniqueness in the exact-match case.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 2, Within and Across families. The ordered-ratio mechanism for the power path is described in the author's classification proof notes, radial single crossing lemma, and in https://prove2.me/theorems/16d88707-66f2-4072-abc1-4e0089053379. The proof below verifies the property for all four paths.

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem SharedBregman20261210.restricted_path_unique_interior
    (A : Mixture) (penalty : ℝ) (hpenalty : 0 < penalty) (path : Path) :
    ∃ c p : ℝ, 0 < c ∧ c < 1 ∧ 0 < p ∧
      ∀ c' p' : ℝ, 0 ≤ c' → c' ≤ 1 → 0 < p' →
        pathRate A.curvature (entropyPenalty penalty) path c p ≤
          pathRate A.curvature (entropyPenalty penalty) path c' p' ∧
        (pathRate A.curvature (entropyPenalty penalty) path c' p' ≤
          pathRate A.curvature (entropyPenalty penalty) path c p → c' = c ∧ p' = p) := by sorry
