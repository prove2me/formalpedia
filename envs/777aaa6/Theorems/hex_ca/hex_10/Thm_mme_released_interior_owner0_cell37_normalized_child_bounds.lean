-- Prove2me | Theorems.hex_ca.hex_10.Thm_mme_released_interior_owner0_cell37_normalized_child_bounds
-- name    : mme_released_interior_owner0_cell37_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T08:41:20.749973+00:00
-- url     : https://prove2.me/theorems/ca108543-a12a-4791-8130-1a6f211cf1be
-- title:
--   Owner 0 parent 37 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_18.hex_86.Thm_mme_released_interior_owner0_cell37_region1_boundary_volume_bound
import Theorems.hex_b8.hex_76.Thm_mme_released_interior_owner0_cell37_region2_boundary_volume_bound
import Theorems.hex_3f.hex_a3.Thm_mme_released_interior_owner0_cell37_region3_boundary_volume_bound
import Theorems.hex_e4.hex_3d.Thm_mme_released_interior_owner0_cell37_region4_boundary_volume_bound
import Theorems.hex_07.hex_8b.Thm_mme_released_interior_owner0_cell37_region5_boundary_volume_bound
import Theorems.hex_d4.hex_8d.Thm_mme_released_interior_owner0_cell37_region1_112_weight_rate_bound
import Theorems.hex_75.hex_4b.Thm_mme_released_interior_owner0_cell37_region2_112_weight_rate_bound
import Theorems.hex_20.hex_ab.Thm_mme_released_interior_owner0_cell37_region3_112_weight_rate_bound
import Theorems.hex_0e.hex_78.Thm_mme_released_interior_owner0_cell37_region4_112_weight_rate_bound
import Theorems.hex_c6.hex_e9.Thm_mme_released_interior_owner0_cell37_region5_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner0_cell37_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 37) → ℝ,
      (∑ c, q c) = (1746909754244838029536737296510434511 / 62500000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 0 37 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 0 37 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 0 37).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 0 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 0 37).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 0 37 c.1 c.2 + ReleasedInterior.splitWeight 0 37 c.1
            (complement (ReleasedInterior.parent_total 37 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
