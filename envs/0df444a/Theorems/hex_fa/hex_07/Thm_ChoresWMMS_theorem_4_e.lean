-- Prove2me | Theorems.hex_fa.hex_07.Thm_ChoresWMMS_theorem_4_e
-- name    : ChoresWMMS.theorem_4_e
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:11:17.129622+00:00
-- url     : https://prove2.me/theorems/fa07d2c0-a6e3-550a-b2b7-db84596d9459
-- title:
--   Theorem 4 strengthened: no allocation better than $(e-\varepsilon)$-WMMS
-- statement:
--   This strengthens Theorem 4 of the mission paper (no allocation is better than $(2-\epsilon)$-WMMS) by replacing the constant $2$ with $e$, following Theorem 5.2 of Nguyen, Elbassioni and Rothe.
--
--   For every $\varepsilon>0$ there is a chore instance with agents $\{1,\dots,n\}$ ($n\ge1$) and items $\{1,\dots,m\}$ such that:
--
--   1. the weights are positive, normalized ($w_1+\dots+w_n=1$), and in decreasing order $w_1\ge\dots\ge w_n$;
--   2. the item costs are nonnegative and additive;
--   3. no allocation of the instance is $\beta$-WMMS for any $\beta<e-\varepsilon$.
--
--   So the universal WMMS approximation factor for chores is at least $e\approx2.718$. Together with the mission's 12-WMMS existence result (improved to 6 on the platform), this places the best universal factor in $[e,6]$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Theorem 5.2 (lower bound e), Section 5.3, p. 14; strengthens Theorem 4 of Li, Wang, Xing, arXiv:2510.06581v2, p. 15.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem theorem_4_e (ε : ℝ) (hε : 0 < ε) :
    ∃ (n m : ℕ) (_ : NeZero n) (I : Instance (Fin n) (Fin m)),
      I.Valid ∧ I.Normalized ∧ Antitone I.w ∧ NoAllocationBetterThan I (Real.exp 1 - ε) := by sorry

end ChoresWMMS
