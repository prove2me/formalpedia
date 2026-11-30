-- Prove2me | Theorems.hex_cf.hex_7c.Thm_mme_released_interior_owner2_cell14_normalized_child_bounds
-- name    : mme_released_interior_owner2_cell14_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T15:39:14.655527+00:00
-- url     : https://prove2.me/theorems/cf7c3507-7ea9-492a-ace7-42a80aaa1211
-- title:
--   Owner 2 parent 14 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_c8.hex_09.Thm_mme_released_interior_owner2_cell14_region0_boundary_volume_bound
import Theorems.hex_2c.hex_2b.Thm_mme_released_interior_owner2_cell14_region2_boundary_volume_bound
import Theorems.hex_13.hex_8d.Thm_mme_released_interior_owner2_cell14_region3_boundary_volume_bound
import Theorems.hex_d5.hex_99.Thm_mme_released_interior_owner2_cell14_region4_boundary_volume_bound
import Theorems.hex_f2.hex_8e.Thm_mme_released_interior_owner2_cell14_region5_boundary_volume_bound
import Theorems.hex_19.hex_55.Thm_mme_released_interior_owner2_cell14_region0_112_weight_rate_bound
import Theorems.hex_4b.hex_bb.Thm_mme_released_interior_owner2_cell14_region2_112_weight_rate_bound
import Theorems.hex_b4.hex_17.Thm_mme_released_interior_owner2_cell14_region3_112_weight_rate_bound
import Theorems.hex_30.hex_05.Thm_mme_released_interior_owner2_cell14_region4_112_weight_rate_bound
import Theorems.hex_be.hex_05.Thm_mme_released_interior_owner2_cell14_region5_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner2_cell14_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 14) → ℝ,
      (∑ c, q c) = (55911060779175072638739972560088602993 / 2000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 2 14 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 2 14 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 2 14).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 2 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 2 14).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 2 14 c.1 c.2 + ReleasedInterior.splitWeight 2 14 c.1
            (complement (ReleasedInterior.parent_total 14 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
