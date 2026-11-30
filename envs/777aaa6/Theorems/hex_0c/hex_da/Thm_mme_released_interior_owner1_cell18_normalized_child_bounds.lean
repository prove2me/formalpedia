-- Prove2me | Theorems.hex_0c.hex_da.Thm_mme_released_interior_owner1_cell18_normalized_child_bounds
-- name    : mme_released_interior_owner1_cell18_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T11:18:39.65198+00:00
-- url     : https://prove2.me/theorems/0cdad29e-3f81-4c8a-aa06-8c6e8f6fc77b
-- title:
--   Owner 1 parent 18 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_d9.hex_2e.Thm_mme_released_interior_owner1_cell18_region0_boundary_volume_bound
import Theorems.hex_ad.hex_ed.Thm_mme_released_interior_owner1_cell18_region1_boundary_volume_bound
import Theorems.hex_c6.hex_e9.Thm_mme_released_interior_owner1_cell18_region4_boundary_volume_bound
import Theorems.hex_c1.hex_5f.Thm_mme_released_interior_owner1_cell18_region0_112_weight_rate_bound
import Theorems.hex_79.hex_89.Thm_mme_released_interior_owner1_cell18_region1_112_weight_rate_bound
import Theorems.hex_18.hex_ba.Thm_mme_released_interior_owner1_cell18_region4_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner1_cell18_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 18) → ℝ,
      (∑ c, q c) = (279801067822603242156308836328378127 / 10000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 1 18 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 1 18 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 1 18).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 1 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 1 18).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 1 18 c.1 c.2 + ReleasedInterior.splitWeight 1 18 c.1
            (complement (ReleasedInterior.parent_total 18 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
