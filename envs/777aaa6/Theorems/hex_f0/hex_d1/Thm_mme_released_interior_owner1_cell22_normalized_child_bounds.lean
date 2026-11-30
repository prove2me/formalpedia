-- Prove2me | Theorems.hex_f0.hex_d1.Thm_mme_released_interior_owner1_cell22_normalized_child_bounds
-- name    : mme_released_interior_owner1_cell22_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T11:32:53.542626+00:00
-- url     : https://prove2.me/theorems/f0d192c6-0b21-48a1-9935-fefa3586c1fd
-- title:
--   Owner 1 parent 22 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_64.hex_cb.Thm_mme_released_interior_owner1_cell22_region0_boundary_volume_bound
import Theorems.hex_9a.hex_f1.Thm_mme_released_interior_owner1_cell22_region1_boundary_volume_bound
import Theorems.hex_bf.hex_8d.Thm_mme_released_interior_owner1_cell22_region2_boundary_volume_bound
import Theorems.hex_98.hex_eb.Thm_mme_released_interior_owner1_cell22_region3_boundary_volume_bound
import Theorems.hex_14.hex_9a.Thm_mme_released_interior_owner1_cell22_region5_boundary_volume_bound
import Theorems.hex_86.hex_91.Thm_mme_released_interior_owner1_cell22_region0_112_weight_rate_bound
import Theorems.hex_4f.hex_5a.Thm_mme_released_interior_owner1_cell22_region1_112_weight_rate_bound
import Theorems.hex_3d.hex_ad.Thm_mme_released_interior_owner1_cell22_region2_112_weight_rate_bound
import Theorems.hex_c7.hex_69.Thm_mme_released_interior_owner1_cell22_region3_112_weight_rate_bound
import Theorems.hex_2a.hex_18.Thm_mme_released_interior_owner1_cell22_region5_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner1_cell22_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 22) → ℝ,
      (∑ c, q c) = (55911428065194343912228844471904701919 / 2000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 1 22 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 1 22 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 1 22).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 1 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 1 22).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 1 22 c.1 c.2 + ReleasedInterior.splitWeight 1 22 c.1
            (complement (ReleasedInterior.parent_total 22 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
