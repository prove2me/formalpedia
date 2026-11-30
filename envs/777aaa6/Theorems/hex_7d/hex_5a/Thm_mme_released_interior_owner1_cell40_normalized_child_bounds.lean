-- Prove2me | Theorems.hex_7d.hex_5a.Thm_mme_released_interior_owner1_cell40_normalized_child_bounds
-- name    : mme_released_interior_owner1_cell40_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T12:04:15.022979+00:00
-- url     : https://prove2.me/theorems/7d5ac791-d37a-483a-8423-9f7bbc4a82c8
-- title:
--   Owner 1 parent 40 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_4e.hex_7e.Thm_mme_released_interior_owner1_cell40_region0_boundary_volume_bound
import Theorems.hex_70.hex_62.Thm_mme_released_interior_owner1_cell40_region1_boundary_volume_bound
import Theorems.hex_14.hex_d6.Thm_mme_released_interior_owner1_cell40_region2_boundary_volume_bound
import Theorems.hex_e0.hex_91.Thm_mme_released_interior_owner1_cell40_region3_boundary_volume_bound
import Theorems.hex_a0.hex_87.Thm_mme_released_interior_owner1_cell40_region4_boundary_volume_bound
import Theorems.hex_bf.hex_09.Thm_mme_released_interior_owner1_cell40_region5_boundary_volume_bound
import Theorems.hex_fa.hex_19.Thm_mme_released_interior_owner1_cell40_region0_112_weight_rate_bound
import Theorems.hex_f5.hex_98.Thm_mme_released_interior_owner1_cell40_region1_112_weight_rate_bound
import Theorems.hex_ea.hex_d5.Thm_mme_released_interior_owner1_cell40_region2_112_weight_rate_bound
import Theorems.hex_07.hex_d6.Thm_mme_released_interior_owner1_cell40_region3_112_weight_rate_bound
import Theorems.hex_ce.hex_8d.Thm_mme_released_interior_owner1_cell40_region4_112_weight_rate_bound
import Theorems.hex_2b.hex_68.Thm_mme_released_interior_owner1_cell40_region5_112_weight_rate_bound
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner1_cell40_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 40) → ℝ,
      (∑ c, q c) = (41917616249553886394834144924812756541 / 2000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 1 40 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 1 40 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 1 40).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 1 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 1 40).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 1 40 c.1 c.2 + ReleasedInterior.splitWeight 1 40 c.1
            (complement (ReleasedInterior.parent_total 40 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
