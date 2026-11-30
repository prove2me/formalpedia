-- Prove2me | Theorems.hex_df.hex_02.Thm_NRR_EMP_VariableBody_partition_piece_area_eq
-- name    : NRR.EMP.VariableBody.partition_piece_area_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:47:54.752981+00:00
-- url     : https://prove2.me/theorems/df023c76-b5c9-5c14-9eb9-c42de707b8b3
-- title:
--   Variable Body: partition piece area eq
-- statement:
--   **Piece area.** Each piece of the variable partition has area `z.1.body.area / n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Partition.lean#L81-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Partition.lean#L81-L87

import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
import Definitions.hex_d6.hex_97.Def_NRR_EMP_VariableBody_Partition
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
omit [CompactSpace X]
variable (z : BodySpace K A × X)

theorem NRR.EMP.VariableBody.partition_piece_area_eq
    (i : Fin n) :
    ((partition sites hA hn z).piece i).area =
      z.1.body.area / (n : ℝ) := by sorry
