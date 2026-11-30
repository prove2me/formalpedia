-- Prove2me | Theorems.hex_e4.hex_8f.Thm_IdentityTesting39_ExactRadius_up_gradient_bounds
-- name    : IdentityTesting39.ExactRadius.up_gradient_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:43:44.284818+00:00
-- url     : https://prove2.me/theorems/e48f5bad-9d90-464b-a89d-f7b4c6c4c8d0
-- title:
--   Derivative inequalities for the triangular and collision costs
-- statement:
--   Let $q\ge0$, $r\ge0$, $w\ge0$. Consider the triangular cost $T_q(r)=(r-q)^2/(r+q)$ and the collision cost $\Phi_q(w)=w^2/(q^2+w)$ (both equal to $0$ when the denominator vanishes), and their derivatives
--
--   $$a=T_q'(r)=1-\frac{4q^2}{(r+q)^2},\qquad b=\Phi_q'(w)=\frac{w(2q^2+w)}{(q^2+w)^2},$$
--
--   with the conventions $a=b=1$ when $q=0$. Then
--
--   1. $-3\le a\le1$ and $0\le b\le1$;
--   2. $q\,a^2\le 9\,T_q(r)$ and $q^2b^2\le4\,\Phi_q(w)$;
--   3. $T_q(r)\le a\,(r-q)$ and $\Phi_q(w)\le b\,w$;
--   4. $T_q(r)\ge0$ and $\Phi_q(w)\ge0$.
--
--   Summed over coordinates at an optimizer, items 2 and 3 give the inequalities of display (5): $n\sum_iq_ia_i^2\le9J$, $n^2\sum_iq_i^2b_i^2\le4J$, $a\cdot(r^*-q)\ge M(r^*)$ and $b\cdot w^*\ge C_I(w^*)$, which control the null variances of the test statistics.
--
--   **Formalization Note** The derivatives are the definitions `meanGradient` and `quadraticGradient`.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §4 display (5) and the bounds -3≤a_i≤1, 0≤b_i≤1 (printed p.5, PDF p.6); Appendix C.2 (printed p.19, PDF p.20)

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

namespace IdentityTesting39.ExactRadius

/-- §4, display (5), printed p.5 / PDF p.6, and Appendix C.2, printed p.19: the pointwise
derivative inequalities for the mean and collision costs. -/
theorem up_gradient_bounds (q r w : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hw : 0 ≤ w) :
    -3 ≤ meanGradient q r ∧ meanGradient q r ≤ 1 ∧
    q * (meanGradient q r)^2 ≤ 9 * triangularCost q r ∧
    triangularCost q r ≤ meanGradient q r * (r - q) ∧
    0 ≤ quadraticGradient q w ∧ quadraticGradient q w ≤ 1 ∧
    q^2 * (quadraticGradient q w)^2 ≤ 4 * collisionCost q w ∧
    collisionCost q w ≤ quadraticGradient q w * w ∧
    0 ≤ triangularCost q r ∧ 0 ≤ collisionCost q w := by sorry

end IdentityTesting39.ExactRadius
