-- Prove2me | Theorems.hex_fe.hex_a0.Thm_SharedBregman20261210_two_scale_threshold
-- name    : SharedBregman20261210.two_scale_threshold
-- status  : Proved
-- author  : @Somehow
-- created : 2026-12-10T10:34:01.459213+00:00
-- url     : https://prove2.me/theorems/fea06d2d-e12a-5ede-9c71-f559cadb8896
-- title:
--   Sharp one-versus-two scale threshold for shared Bregman geometry
-- statement:
--   Fix $0<a<b<1$, $\lambda>0$, and let the unknown loss mix the entropy scales $a,b$ with weight in $[1/2-\delta,1/2+\delta]$, where $0\le\delta\le1/2$. Suppose $(K_b-K_a)/(M+B)$ has an interior maximizer, where $K_a(u)=a/(1-au)$, $M=(K_a+K_b)/2$, and $B(u)=\lambda/(1-u)$.
--
--   The minimum number of entropy scale terms needed to attain the unrestricted minimax contraction factor is
--   $$
--   \begin{cases}
--   1,& \displaystyle\delta\ge\frac{b-a}{2(2-a-b)},\\[3pt]
--   2,& \displaystyle\delta<\frac{b-a}{2(2-a-b)}.
--   \end{cases}
--   $$
--   The threshold depends on the two loss scales. The penalty weight still enters the minimax factor and the location of the worst state.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 3. Author proof note Exact lossless tests for shared scalar Bregman geometry, Section 3, eq. (7) and its proof (10 December 2026).

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem SharedBregman20261210.two_scale_threshold : TwoScaleThreshold := by sorry
