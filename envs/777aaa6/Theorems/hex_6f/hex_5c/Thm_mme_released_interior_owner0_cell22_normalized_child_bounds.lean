-- Prove2me | Theorems.hex_6f.hex_5c.Thm_mme_released_interior_owner0_cell22_normalized_child_bounds
-- name    : mme_released_interior_owner0_cell22_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T07:37:00.940994+00:00
-- url     : https://prove2.me/theorems/6f5cac23-d24e-4400-8ac1-87debcb4f562
-- title:
--   Owner 0 parent 22 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_5f.hex_7e.Thm_mme_released_interior_owner0_cell22_region0_boundary_volume_bound
import Theorems.hex_f1.hex_b6.Thm_mme_released_interior_owner0_cell22_region1_boundary_volume_bound
import Theorems.hex_a1.hex_7d.Thm_mme_released_interior_owner0_cell22_region3_boundary_volume_bound
import Theorems.hex_2e.hex_72.Thm_mme_released_interior_owner0_cell22_region4_boundary_volume_bound
import Theorems.hex_24.hex_fe.Thm_mme_released_interior_owner0_cell22_region5_boundary_volume_bound
import Theorems.hex_c3.hex_e3.Thm_mme_released_interior_owner0_cell22_region0_112_weight_rate_bound
import Theorems.hex_e3.hex_64.Thm_mme_released_interior_owner0_cell22_region1_112_weight_rate_bound
import Theorems.hex_60.hex_86.Thm_mme_released_interior_owner0_cell22_region3_112_weight_rate_bound
import Theorems.hex_dd.hex_22.Thm_mme_released_interior_owner0_cell22_region4_112_weight_rate_bound
import Theorems.hex_e2.hex_81.Thm_mme_released_interior_owner0_cell22_region5_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner0_cell22_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 22) → ℝ,
      (∑ c, q c) = (27956495708599857011379374607152734953 / 1000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 0 22 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 0 22 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 0 22).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 0 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 0 22).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 0 22 c.1 c.2 + ReleasedInterior.splitWeight 0 22 c.1
            (complement (ReleasedInterior.parent_total 22 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
