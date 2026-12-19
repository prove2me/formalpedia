-- Prove2me | Theorems.hex_ec.hex_fe.Thm_SharedBregman20261210_interior_one_scale
-- name    : SharedBregman20261210.interior_one_scale
-- status  : Proved
-- author  : @Somehow
-- created : 2026-12-10T10:34:00.779075+00:00
-- url     : https://prove2.me/theorems/ecfe59f3-f8d6-5aa9-88dd-cbe699571e9b
-- title:
--   Exact one-scale criterion for shared Bregman geometry
-- statement:
--   Let $A_-\le A_+$ be finite positive entropy mixtures with component scales strictly between zero and one, and let $B(u)=\lambda/(1-u)$ on $[0,1)$ with $\lambda>0$. Put $M=(A_-+A_+)/2$ and $r=(A_+-A_-)/(2(M+B))$. Assume $r$ is maximized at $u_*\in(0,1)$ and write $R_*=r(u_*)$.
--
--   There exists a single-scale design $v(u)=p/(1-cu)$, $p>0$ and $0\le c\le1$, attaining the unrestricted minimax factor $R_*$ if and only if
--   $$
--   M(0)-p_{\rm tan}
--   \le \frac{(R_*-r(0))(M(0)+\lambda)}{1+R_*},\qquad
--   p_{\rm tan}=\frac{M(u_*)^2}{M(u_*)+u_*M'(u_*)}.
--   $$
--   When the inequality holds, the unique feasible pair is $(p_{\rm tan},M'(u_*)/(M(u_*)+u_*M'(u_*)))$. The Lean statement uses the equivalent form $(1+R_*)p_{\rm tan}+R_*\lambda\ge A_+(0)$. This turns a global one-scale design problem into a center test once the worst state is known.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 3. Author proof note Exact lossless tests for shared scalar Bregman geometry, eq. (1) and Sections 2.1–2.2 (10 December 2026).

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem SharedBregman20261210.interior_one_scale : InteriorCriterion := by sorry
