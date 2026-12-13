-- Prove2me | Theorems.hex_f2.hex_07.Thm_Snaky_race_bound_18
-- name    : Snaky.race_bound_18
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-13T13:02:10.758972+00:00
-- url     : https://prove2.me/theorems/f207c0a7-2663-5397-b331-68d8c7fe8638
-- title:
--   Snaky in 18 Maker moves
-- statement:
--   Maker has a legal strategy on the grid $\mathbb{Z}^2$ guaranteeing a Snaky (a translate/rotate of the fixed six-cell snake) within 18 of his own claims, against any legal Breaker reply sequence: the policy is everywhere fresh, Maker's 18th pile has exactly 18 stones, the piles stay disjoint, and the winning pile contains a Snaky. The strategy is the 1,973-card certificate policy (Sieben's strategy, gotrevor's cards, MultiAgency policy), with card soundness connecting the certificate to arbitrary off-region replies. No optimality claim is made.
-- source:
--   mvp593/math snaky benchmark-18 bundle, Submission/PlaneBound.lean theorem Snaky.race_bound_18 (Apache-2.0; credits: Nandor Sieben strategy, gotrevor cards, MultiAgency inherited policy). Retargeted to Lean v4.33.1 (Gen17s18.All split into AllA/AllB for server memory; cross-module privates de-privatized).

import Definitions.hex_35.hex_11.Def_SSubmissionPlaneBound
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Snaky

theorem race_bound_18 : BigOSpeedrun.Snaky.Bound 18 := by sorry

end Snaky
