-- Prove2me | Theorems.hex_fd.hex_8e.Thm_NRR_ConvexPartition_piece_subset
-- name    : NRR.ConvexPartition.piece_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:18:43.407546+00:00
-- url     : https://prove2.me/theorems/fd8e9a1e-b09c-5fc8-beaf-fb38d753798c
-- title:
--   Convex Partition: piece subset
-- statement:
--   Each piece of a convex partition is a subset of the ambient body `K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Partition/ConvexPartition.lean#L67-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Partition/ConvexPartition.lean#L67-L69

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.ConvexPartition

theorem NRR.ConvexPartition.piece_subset {K : Body} {n : ℕ} (P : ConvexPartition K n) (i : Fin n) :
    (P.piece i : Set E2) ⊆ (K : Set E2) := by sorry
