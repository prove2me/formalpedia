-- Prove2me | Theorems.hex_e9.hex_a2.Thm_TargetingNoTransfers_uniform_redistribution_bound
-- name    : TargetingNoTransfers.uniform_redistribution_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:03:47.718288+00:00
-- url     : https://prove2.me/theorems/e9a2f640-aa7d-5acc-95f9-28a915fb5bde
-- title:
--   The opportunity cost of a group’s supply
-- statement:
--   At an optimal division of supplies, each group's welfare covers the value of distributing its assigned goods uniformly to rival groups, good by good:
--   $$\sum_i s_{ri}\max_{k\ne r}\eta_{ki}\le W_r(s_r).$$
--
--   This opportunity-cost bound compares an optimal division with the feasible uniform reallocation in the exclusion argument.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix E.1, p. 63, reallocation following (43)

import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups
open MeasureTheory TargetingNoTransfers

theorem TargetingNoTransfers.uniform_redistribution_bound {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (sr : Fin R → Pt N) (hsr : SolvesOuter GP sr) (r : Fin R) :
    ∑ i, maxOther (fun k => etaGroup GP k i) r * sr r i ≤ groupValue GP r (sr r) := by sorry
