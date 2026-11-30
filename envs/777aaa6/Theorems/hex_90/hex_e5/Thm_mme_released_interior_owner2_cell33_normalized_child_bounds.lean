-- Prove2me | Theorems.hex_90.hex_e5.Thm_mme_released_interior_owner2_cell33_normalized_child_bounds
-- name    : mme_released_interior_owner2_cell33_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T16:42:14.500768+00:00
-- url     : https://prove2.me/theorems/90e58c9b-d690-461f-b94e-6fde8fe9bed6
-- title:
--   Owner 2 parent 33 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_43.hex_77.Thm_mme_released_interior_owner2_cell33_region0_boundary_volume_bound
import Theorems.hex_a3.hex_01.Thm_mme_released_interior_owner2_cell33_region1_boundary_volume_bound
import Theorems.hex_37.hex_b2.Thm_mme_released_interior_owner2_cell33_region4_boundary_volume_bound
import Theorems.hex_f1.hex_d3.Thm_mme_released_interior_owner2_cell33_region0_112_weight_rate_bound
import Theorems.hex_4f.hex_f0.Thm_mme_released_interior_owner2_cell33_region1_112_weight_rate_bound
import Theorems.hex_85.hex_fb.Thm_mme_released_interior_owner2_cell33_region4_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner2_cell33_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 33) → ℝ,
      (∑ c, q c) = (16375558125177308561623394745728129491 / 500000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 2 33 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 2 33 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 2 33).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 2 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 2 33).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 2 33 c.1 c.2 + ReleasedInterior.splitWeight 2 33 c.1
            (complement (ReleasedInterior.parent_total 33 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
