-- Prove2me | Theorems.hex_1a.hex_82.Thm_mme_released_interior_owner1_cell36_normalized_child_bounds
-- name    : mme_released_interior_owner1_cell36_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T11:55:55.75498+00:00
-- url     : https://prove2.me/theorems/1a825a34-8381-4f65-8e66-06b71c8a62c2
-- title:
--   Owner 1 parent 36 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_59.hex_0f.Thm_mme_released_interior_owner1_cell36_region1_boundary_volume_bound
import Theorems.hex_84.hex_38.Thm_mme_released_interior_owner1_cell36_region2_boundary_volume_bound
import Theorems.hex_b4.hex_a9.Thm_mme_released_interior_owner1_cell36_region3_boundary_volume_bound
import Theorems.hex_0d.hex_ce.Thm_mme_released_interior_owner1_cell36_region4_boundary_volume_bound
import Theorems.hex_91.hex_ec.Thm_mme_released_interior_owner1_cell36_region5_boundary_volume_bound
import Theorems.hex_55.hex_df.Thm_mme_released_interior_owner1_cell36_region1_112_weight_rate_bound
import Theorems.hex_ef.hex_cf.Thm_mme_released_interior_owner1_cell36_region2_112_weight_rate_bound
import Theorems.hex_5b.hex_b7.Thm_mme_released_interior_owner1_cell36_region3_112_weight_rate_bound
import Theorems.hex_07.hex_f1.Thm_mme_released_interior_owner1_cell36_region4_112_weight_rate_bound
import Theorems.hex_14.hex_e4.Thm_mme_released_interior_owner1_cell36_region5_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner1_cell36_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 36) → ℝ,
      (∑ c, q c) = (55900458587968497844893111876861295759 / 2000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 1 36 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 1 36 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 1 36).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 1 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 1 36).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 1 36 c.1 c.2 + ReleasedInterior.splitWeight 1 36 c.1
            (complement (ReleasedInterior.parent_total 36 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
