-- Prove2me | Theorems.hex_e7.hex_eb.Thm_NRR_EMP_sum_powerPartitionPerimeterDeviation_eq_zero
-- name    : NRR.EMP.sum_powerPartitionPerimeterDeviation_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:36:02.827396+00:00
-- url     : https://prove2.me/theorems/e7eba7c7-5478-5c85-83eb-6b128db47fea
-- title:
--   EMP: sum power Partition Perimeter Deviation eq zero
-- statement:
--   The perimeter-deviation vector of the canonical equal-area power partition sums to zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPerimeter.lean#L59-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPerimeter.lean#L59-L62

import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.sum_powerPartitionPerimeterDeviation_eq_zero
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) :
    ∑ i, EMP.powerPartitionPerimeterDeviation K s hn hK i = 0 := by sorry
