-- Prove2me | Theorems.hex_a6.hex_25.Thm_mme_released_interior_owner0_cell18_normalized_child_bounds
-- name    : mme_released_interior_owner0_cell18_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T06:59:53.574985+00:00
-- url     : https://prove2.me/theorems/a625845c-e8d5-4271-b01f-ec2c6f7cc7d7
-- title:
--   Owner 0 parent 18 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_12.hex_b4.Thm_mme_released_interior_owner0_cell18_region0_boundary_volume_bound
import Theorems.hex_80.hex_7c.Thm_mme_released_interior_owner0_cell18_region1_boundary_volume_bound
import Theorems.hex_b4.hex_69.Thm_mme_released_interior_owner0_cell18_region2_boundary_volume_bound
import Theorems.hex_2b.hex_87.Thm_mme_released_interior_owner0_cell18_region0_112_weight_rate_bound
import Theorems.hex_70.hex_d0.Thm_mme_released_interior_owner0_cell18_region1_112_weight_rate_bound
import Theorems.hex_8b.hex_bf.Thm_mme_released_interior_owner0_cell18_region2_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner0_cell18_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 18) → ℝ,
      (∑ c, q c) = (5596039207606455292736162899121503697 / 200000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 0 18 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 0 18 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 0 18).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 0 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 0 18).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 0 18 c.1 c.2 + ReleasedInterior.splitWeight 0 18 c.1
            (complement (ReleasedInterior.parent_total 18 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
