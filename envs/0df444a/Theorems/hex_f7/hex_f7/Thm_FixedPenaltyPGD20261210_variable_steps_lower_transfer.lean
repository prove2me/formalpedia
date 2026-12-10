-- Prove2me | Theorems.hex_f7.hex_f7.Thm_FixedPenaltyPGD20261210_variable_steps_lower_transfer
-- name    : FixedPenaltyPGD20261210.variable_steps_lower_transfer
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T10:34:18.833248+00:00
-- url     : https://prove2.me/theorems/f7f7bef6-161a-5e7f-80ac-b5d267add1be
-- title:
--   Fixed-penalty PGD lower bounds transfer to every prescribed finite schedule
-- statement:
--   Let $r$ be any fixed proper closed convex penalty with a nonsingleton domain, $\mu_r$ its best strong-convexity modulus, and $\gamma_0,\ldots,\gamma_{N-1}\in(0,2/L)$ any prescribed nonempty schedule. Use the last executed gradient mapping squared divided by $L$ times the objective decrease on instances of positive decrease.
--
--   Every value of this ratio attained by a one-dimensional instance with the same schedule and quadratic penalty $\mu_r t^2/2$ can be approximated arbitrarily closely by an instance with the prescribed penalty $r$ in its original dimension. Only the convex $L$-smooth loss and feasible initial point are chosen anew. Consequently any such scalar matching witness provides a lower bound for the fixed-penalty problem with the prescribed schedule.
-- source:
--   Exact Proximal Gradient Bounds for Every Fixed Convex Penalty, v2, Contribution 1, final sentence. Sharpness proof and finite error comparison in Section 2 of the author's revised exact-curve manuscript, Proposition 2.6. Constant-schedule theorem: https://prove2.me/theorems/74766593-41e8-45f7-ae2a-cb31e0cc04ec.

import Definitions.hex_df.hex_dd.Def_FixedPenaltyPGD20261210_Schedule

open FixedPenaltyPGD20261210

theorem FixedPenaltyPGD20261210.variable_steps_lower_transfer : ScheduleRatioTransfer := by sorry
