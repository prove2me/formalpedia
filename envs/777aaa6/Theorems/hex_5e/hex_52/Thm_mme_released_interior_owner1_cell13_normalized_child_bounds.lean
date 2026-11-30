-- Prove2me | Theorems.hex_5e.hex_52.Thm_mme_released_interior_owner1_cell13_normalized_child_bounds
-- name    : mme_released_interior_owner1_cell13_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T10:51:49.261478+00:00
-- url     : https://prove2.me/theorems/5e522c69-e204-4f10-9706-2d04243364b7
-- title:
--   Owner 1 parent 13 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_3f.hex_d4.Thm_mme_released_interior_owner1_cell13_region0_boundary_volume_bound
import Theorems.hex_bb.hex_94.Thm_mme_released_interior_owner1_cell13_region2_boundary_volume_bound
import Theorems.hex_e4.hex_5a.Thm_mme_released_interior_owner1_cell13_region3_boundary_volume_bound
import Theorems.hex_18.hex_ed.Thm_mme_released_interior_owner1_cell13_region0_112_weight_rate_bound
import Theorems.hex_f3.hex_9a.Thm_mme_released_interior_owner1_cell13_region2_112_weight_rate_bound
import Theorems.hex_7f.hex_29.Thm_mme_released_interior_owner1_cell13_region3_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner1_cell13_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 13) → ℝ,
      (∑ c, q c) = (32780743034895629908056471634531189791 / 1000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 1 13 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 1 13 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 1 13).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 1 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 1 13).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 1 13 c.1 c.2 + ReleasedInterior.splitWeight 1 13 c.1
            (complement (ReleasedInterior.parent_total 13 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
