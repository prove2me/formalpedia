-- Prove2me | Theorems.hex_e4.hex_d9.Thm_NRR_MetricTools_continuous_infDist
-- name    : NRR.MetricTools.continuous_infDist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:02.779544+00:00
-- url     : https://prove2.me/theorems/e4d959d4-e8ef-57e2-8d27-fa6f13ceb655
-- title:
--   Metric Tools: continuous inf Dist
-- statement:
--   Distance to a set is a continuous function of the point (Mathlib's 1-Lipschitz theorem).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L20-L23
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L20-L23

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]

theorem NRR.MetricTools.continuous_infDist
    (S : Set Z) :
    Continuous fun z : Z => Metric.infDist z S := by sorry
