-- Prove2me | Theorems.hex_b4.hex_07.Thm_mme_released_interior_owner0_cell40_normalized_child_bounds
-- name    : mme_released_interior_owner0_cell40_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T08:44:04.792073+00:00
-- url     : https://prove2.me/theorems/b4078bdc-7394-4634-9d3c-0f60661b3ff1
-- title:
--   Owner 0 parent 40 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_a6.hex_6c.Thm_mme_released_interior_owner0_cell40_region0_boundary_volume_bound
import Theorems.hex_19.hex_94.Thm_mme_released_interior_owner0_cell40_region1_boundary_volume_bound
import Theorems.hex_32.hex_7d.Thm_mme_released_interior_owner0_cell40_region2_boundary_volume_bound
import Theorems.hex_c1.hex_9c.Thm_mme_released_interior_owner0_cell40_region3_boundary_volume_bound
import Theorems.hex_df.hex_c1.Thm_mme_released_interior_owner0_cell40_region4_boundary_volume_bound
import Theorems.hex_e3.hex_74.Thm_mme_released_interior_owner0_cell40_region5_boundary_volume_bound
import Theorems.hex_e6.hex_1a.Thm_mme_released_interior_owner0_cell40_region0_112_weight_rate_bound
import Theorems.hex_e4.hex_00.Thm_mme_released_interior_owner0_cell40_region1_112_weight_rate_bound
import Theorems.hex_93.hex_e1.Thm_mme_released_interior_owner0_cell40_region2_112_weight_rate_bound
import Theorems.hex_5c.hex_67.Thm_mme_released_interior_owner0_cell40_region3_112_weight_rate_bound
import Theorems.hex_4d.hex_8b.Thm_mme_released_interior_owner0_cell40_region4_112_weight_rate_bound
import Theorems.hex_73.hex_9d.Thm_mme_released_interior_owner0_cell40_region5_112_weight_rate_bound
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner0_cell40_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 40) → ℝ,
      (∑ c, q c) = (20958781485217456605323095027080965259 / 1000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 0 40 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 0 40 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 0 40).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 0 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 0 40).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 0 40 c.1 c.2 + ReleasedInterior.splitWeight 0 40 c.1
            (complement (ReleasedInterior.parent_total 40 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
