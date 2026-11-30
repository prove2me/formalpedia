-- Prove2me | Theorems.hex_ac.hex_31.Thm_mme_released_interior_owner0_cell21_normalized_child_bounds
-- name    : mme_released_interior_owner0_cell21_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T07:29:09.977661+00:00
-- url     : https://prove2.me/theorems/ac319356-0f16-47d4-86c9-e35581a0cfe9
-- title:
--   Owner 0 parent 21 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_bd.hex_21.Thm_mme_released_interior_owner0_cell21_region0_boundary_volume_bound
import Theorems.hex_ea.hex_76.Thm_mme_released_interior_owner0_cell21_region1_boundary_volume_bound
import Theorems.hex_5f.hex_19.Thm_mme_released_interior_owner0_cell21_region2_boundary_volume_bound
import Theorems.hex_a2.hex_1c.Thm_mme_released_interior_owner0_cell21_region3_boundary_volume_bound
import Theorems.hex_6d.hex_84.Thm_mme_released_interior_owner0_cell21_region4_boundary_volume_bound
import Theorems.hex_1f.hex_e1.Thm_mme_released_interior_owner0_cell21_region5_boundary_volume_bound
import Theorems.hex_c5.hex_37.Thm_mme_released_interior_owner0_cell21_region0_112_weight_rate_bound
import Theorems.hex_e4.hex_18.Thm_mme_released_interior_owner0_cell21_region1_112_weight_rate_bound
import Theorems.hex_c4.hex_ed.Thm_mme_released_interior_owner0_cell21_region2_112_weight_rate_bound
import Theorems.hex_9a.hex_f3.Thm_mme_released_interior_owner0_cell21_region3_112_weight_rate_bound
import Theorems.hex_fd.hex_38.Thm_mme_released_interior_owner0_cell21_region4_112_weight_rate_bound
import Theorems.hex_93.hex_09.Thm_mme_released_interior_owner0_cell21_region5_112_weight_rate_bound
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner0_cell21_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 21) → ℝ,
      (∑ c, q c) = (16828724279539117713590373885526767609 / 500000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 0 21 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 0 21 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 0 21).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 0 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 0 21).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 0 21 c.1 c.2 + ReleasedInterior.splitWeight 0 21 c.1
            (complement (ReleasedInterior.parent_total 21 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
