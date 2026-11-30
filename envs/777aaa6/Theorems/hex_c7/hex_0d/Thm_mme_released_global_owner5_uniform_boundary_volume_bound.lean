-- Prove2me | Theorems.hex_c7.hex_0d.Thm_mme_released_global_owner5_uniform_boundary_volume_bound
-- name    : mme_released_global_owner5_uniform_boundary_volume_bound
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T05:49:42.466755+00:00
-- url     : https://prove2.me/theorems/c70d3556-8bd1-45ce-89c8-9ff9cb650678
-- title:
--   Outer owner 5 has boundary bounds uniform in the free-mode choice
-- statement:
--   The checked cell certificates give one explicit lower bound per boundary shape, valid for every zero coordinate selected by extraction. The finite comparison takes a minimum only among the free-mode choices of that one boundary cell. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_08.hex_80.Thm_mme_released_global_owner5_cell0_boundary_volume_bound
import Theorems.hex_c6.hex_de.Thm_mme_released_global_owner5_cell1_boundary_volume_bound
import Theorems.hex_02.hex_65.Thm_mme_released_global_owner5_cell2_boundary_volume_bound
import Theorems.hex_fe.hex_8e.Thm_mme_released_global_owner5_cell3_boundary_volume_bound
import Theorems.hex_97.hex_93.Thm_mme_released_global_owner5_cell4_boundary_volume_bound
import Theorems.hex_14.hex_b0.Thm_mme_released_global_owner5_cell5_boundary_volume_bound
import Theorems.hex_79.hex_4c.Thm_mme_released_global_owner5_cell6_boundary_volume_bound
import Theorems.hex_54.hex_dd.Thm_mme_released_global_owner5_cell7_boundary_volume_bound
import Theorems.hex_65.hex_21.Thm_mme_released_global_owner5_cell8_boundary_volume_bound
import Theorems.hex_9d.hex_a5.Thm_mme_released_global_owner5_cell9_boundary_volume_bound
import Theorems.hex_75.hex_25.Thm_mme_released_global_owner5_cell16_boundary_volume_bound
import Theorems.hex_0c.hex_5a.Thm_mme_released_global_owner5_cell17_boundary_volume_bound
import Theorems.hex_d5.hex_ae.Thm_mme_released_global_owner5_cell23_boundary_volume_bound
import Theorems.hex_b1.hex_e8.Thm_mme_released_global_owner5_cell24_boundary_volume_bound
import Theorems.hex_6f.hex_2a.Thm_mme_released_global_owner5_cell29_boundary_volume_bound
import Theorems.hex_45.hex_18.Thm_mme_released_global_owner5_cell30_boundary_volume_bound
import Theorems.hex_31.hex_ff.Thm_mme_released_global_owner5_cell34_boundary_volume_bound
import Theorems.hex_84.hex_f4.Thm_mme_released_global_owner5_cell35_boundary_volume_bound
import Theorems.hex_63.hex_f8.Thm_mme_released_global_owner5_cell38_boundary_volume_bound
import Theorems.hex_e5.hex_1a.Thm_mme_released_global_owner5_cell39_boundary_volume_bound
import Theorems.hex_c4.hex_04.Thm_mme_released_global_owner5_cell41_boundary_volume_bound
import Theorems.hex_e2.hex_e2.Thm_mme_released_global_owner5_cell42_boundary_volume_bound
import Theorems.hex_04.hex_04.Thm_mme_released_global_owner5_cell43_boundary_volume_bound
import Theorems.hex_a0.hex_5c.Thm_mme_released_global_owner5_cell44_boundary_volume_bound
open scoped BigOperators
open MME MME.RegionRate MME.ReleasedGlobal MME.MoreAsymmetryExactSeed
open MME.RecursiveYZ.Boundary

theorem mme_released_global_owner5_uniform_boundary_volume_bound (s : Fin 45) (z : Fin 3)
    (hz : ((shape s).val z).val = 0) :
    (denominator : ℝ) ^ 5 * ((([0, 49647854, 2487425428, 30161682257, 85580652520, 30068852496, 2518420453, 49984871, 0, 49396635, 0, 0, 0, 0, 0, 0, 49298498, 2462054477, 0, 0, 0, 0, 0, 2502852454, 29848185450, 0, 0, 0, 0, 29843118026, 85535730403, 0, 0, 0, 83899420204, 30295651400, 0, 0, 29918250959, 2562399822, 0, 2531327790, 49892168, 49891812, 0] : List ℕ).getD s.val 0 : ℝ) / 1000000000000) ≤
      massEntropy (fun w ↦ (wordCounts 5 (z + 1) (shapeEquiv s) w : ℝ)) +
        (∑ w, (wordCounts 5 (z + 1) (shapeEquiv s) w : ℝ) * (ones w : ℝ)) * Real.log 5 := by sorry
