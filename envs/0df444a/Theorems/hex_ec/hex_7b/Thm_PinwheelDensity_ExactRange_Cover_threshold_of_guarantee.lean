-- Prove2me | Theorems.hex_ec.hex_7b.Thm_PinwheelDensity_ExactRange_Cover_threshold_of_guarantee
-- name    : PinwheelDensity.ExactRange.Cover.threshold_of_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:05:31.585625+00:00
-- url     : https://prove2.me/theorems/ec7be130-3144-499b-b877-a31521801758
-- title:
--   $G(m)=c(m)$ is attained once $S(m,c(m))$ holds
-- statement:
--   Let $m\ge1$ and $c(m)=1-\frac{m-1}{m(m+1)}$. Suppose the guarantee $S(m,c(m))$ holds: every list of integer periods, all at least $m$, with density at most $c(m)$ is schedulable. Then $c(m)$ is the greatest element of the threshold set
--
--   $$
--   \{\delta\in\mathbb R:\ \text{every list of integer periods}\ \ge m\ \text{with density}\le\delta\ \text{is schedulable}\},
--   $$
--
--   and hence $G(m)=\sup$ of this set equals $c(m)$.
--
--   Membership of $c(m)$ is the hypothesis. For the upper bound, if $\delta>c(m)$, the sharpness instances $(m,(m+1)^{[m-1]},x)$ of Proposition 2.3 have density $c(m)+1/x\le\delta$ for large $x$ and are unschedulable. This reduces Theorems 1.2 and 1.3 of the source to their guarantee parts.
-- source:
--   Arisan, mission paper 387, Section 2.1, Proposition 2.3 (sharpness) and Theorems 1.2–1.3, p. 2

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable

namespace PinwheelDensity.ExactRange.Cover

theorem threshold_of_guarantee (m : ℕ) (hm : 1 ≤ m) (hG : Guarantee m (c m)) :
    G m = ((c m : ℚ) : ℝ) ∧ IsGreatest (ThresholdSet m) ((c m : ℚ) : ℝ) := by sorry

end PinwheelDensity.ExactRange.Cover
