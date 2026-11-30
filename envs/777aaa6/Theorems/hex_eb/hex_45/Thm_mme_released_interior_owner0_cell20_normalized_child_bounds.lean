-- Prove2me | Theorems.hex_eb.hex_45.Thm_mme_released_interior_owner0_cell20_normalized_child_bounds
-- name    : mme_released_interior_owner0_cell20_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T07:14:44.759359+00:00
-- url     : https://prove2.me/theorems/eb453523-5b36-466d-b90a-6aadcdb3a4b2
-- title:
--   Owner 0 parent 20 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_86.hex_1a.Thm_mme_released_interior_owner0_cell20_region2_boundary_volume_bound
import Theorems.hex_ba.hex_c0.Thm_mme_released_interior_owner0_cell20_region3_boundary_volume_bound
import Theorems.hex_0d.hex_ca.Thm_mme_released_interior_owner0_cell20_region4_boundary_volume_bound
import Theorems.hex_95.hex_04.Thm_mme_released_interior_owner0_cell20_region5_boundary_volume_bound
import Theorems.hex_dd.hex_96.Thm_mme_released_interior_owner0_cell20_region2_112_weight_rate_bound
import Theorems.hex_06.hex_ce.Thm_mme_released_interior_owner0_cell20_region3_112_weight_rate_bound
import Theorems.hex_e6.hex_56.Thm_mme_released_interior_owner0_cell20_region4_112_weight_rate_bound
import Theorems.hex_af.hex_49.Thm_mme_released_interior_owner0_cell20_region5_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner0_cell20_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 20) → ℝ,
      (∑ c, q c) = (34908403681192017532072207454399075531 / 1000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 0 20 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 0 20 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 0 20).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 0 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 0 20).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 0 20 c.1 c.2 + ReleasedInterior.splitWeight 0 20 c.1
            (complement (ReleasedInterior.parent_total 20 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
