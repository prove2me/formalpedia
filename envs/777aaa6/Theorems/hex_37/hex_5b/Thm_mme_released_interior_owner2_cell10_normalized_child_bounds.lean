-- Prove2me | Theorems.hex_37.hex_5b.Thm_mme_released_interior_owner2_cell10_normalized_child_bounds
-- name    : mme_released_interior_owner2_cell10_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T15:22:56.142615+00:00
-- url     : https://prove2.me/theorems/375b56a2-ada0-4409-a149-9445143bd670
-- title:
--   Owner 2 parent 10 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_98.hex_1c.Thm_mme_released_interior_owner2_cell10_region0_boundary_volume_bound
import Theorems.hex_a2.hex_2a.Thm_mme_released_interior_owner2_cell10_region1_boundary_volume_bound
import Theorems.hex_a8.hex_4c.Thm_mme_released_interior_owner2_cell10_region2_boundary_volume_bound
import Theorems.hex_c4.hex_86.Thm_mme_released_interior_owner2_cell10_region3_boundary_volume_bound
import Theorems.hex_f1.hex_3e.Thm_mme_released_interior_owner2_cell10_region4_boundary_volume_bound
import Theorems.hex_6c.hex_11.Thm_mme_released_interior_owner2_cell10_region5_boundary_volume_bound
import Theorems.hex_73.hex_c2.Thm_mme_released_interior_owner2_cell10_region0_112_weight_rate_bound
import Theorems.hex_34.hex_d6.Thm_mme_released_interior_owner2_cell10_region1_112_weight_rate_bound
import Theorems.hex_5b.hex_29.Thm_mme_released_interior_owner2_cell10_region2_112_weight_rate_bound
import Theorems.hex_90.hex_20.Thm_mme_released_interior_owner2_cell10_region3_112_weight_rate_bound
import Theorems.hex_5e.hex_eb.Thm_mme_released_interior_owner2_cell10_region4_112_weight_rate_bound
import Theorems.hex_a7.hex_49.Thm_mme_released_interior_owner2_cell10_region5_112_weight_rate_bound
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner2_cell10_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 10) → ℝ,
      (∑ c, q c) = (20971101461160547608204580086705744069 / 1000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 2 10 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 2 10 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 2 10).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 2 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 2 10).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 2 10 c.1 c.2 + ReleasedInterior.splitWeight 2 10 c.1
            (complement (ReleasedInterior.parent_total 10 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
