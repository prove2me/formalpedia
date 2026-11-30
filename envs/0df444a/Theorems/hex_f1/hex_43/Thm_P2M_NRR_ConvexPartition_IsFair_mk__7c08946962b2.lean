-- Prove2me | Theorems.hex_f1.hex_43.Thm_P2M_NRR_ConvexPartition_IsFair_mk__7c08946962b2
-- name    : P2M_NRR_ConvexPartition_IsFair_mk__7c08946962b2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:39:19.830277+00:00
-- url     : https://prove2.me/theorems/f14372d7-5ada-5179-86fb-b1b8935c6420
-- title:
--   P2 M NRR Convex Partition Is Fair mk  7c08946962b2: P2 M NRR Convex Partition Is Fair mk  7c08946962b2
-- statement:
--   Build a fair partition from equal area and equal perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/FairPartition/Predicates.lean#L51-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/FairPartition/Predicates.lean#L51-L52

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
set_option autoImplicit true
open NRR
open NRR.ConvexPartition
variable {K : Body} {n : ℕ}

theorem P2M_NRR_ConvexPartition_IsFair_mk__7c08946962b2 {P : ConvexPartition K n}
    (hA : P.IsEqualArea) (hP : P.HasEqualPerimeter) : P.IsFair := by sorry

alias «NRR».«ConvexPartition».«IsFair».«mk'» := P2M_NRR_ConvexPartition_IsFair_mk__7c08946962b2
