-- Prove2me | Theorems.hex_cd.hex_87.Thm_mme_released_interior_owner0_cell14_normalized_child_bounds
-- name    : mme_released_interior_owner0_cell14_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T06:47:20.817058+00:00
-- url     : https://prove2.me/theorems/cd87c950-f4b2-4150-994d-6c6317a55eed
-- title:
--   Owner 0 parent 14 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_28.hex_a0.Thm_mme_released_interior_owner0_cell14_region0_boundary_volume_bound
import Theorems.hex_2d.hex_2d.Thm_mme_released_interior_owner0_cell14_region1_boundary_volume_bound
import Theorems.hex_69.hex_d9.Thm_mme_released_interior_owner0_cell14_region2_boundary_volume_bound
import Theorems.hex_25.hex_74.Thm_mme_released_interior_owner0_cell14_region4_boundary_volume_bound
import Theorems.hex_96.hex_dd.Thm_mme_released_interior_owner0_cell14_region5_boundary_volume_bound
import Theorems.hex_44.hex_c6.Thm_mme_released_interior_owner0_cell14_region0_112_weight_rate_bound
import Theorems.hex_7e.hex_6c.Thm_mme_released_interior_owner0_cell14_region1_112_weight_rate_bound
import Theorems.hex_7d.hex_20.Thm_mme_released_interior_owner0_cell14_region2_112_weight_rate_bound
import Theorems.hex_0a.hex_fd.Thm_mme_released_interior_owner0_cell14_region4_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_owner0_cell14_region5_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner0_cell14_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 14) → ℝ,
      (∑ c, q c) = (55911993505513970825480047074998858661 / 2000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 0 14 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 0 14 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 0 14).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 0 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 0 14).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 0 14 c.1 c.2 + ReleasedInterior.splitWeight 0 14 c.1
            (complement (ReleasedInterior.parent_total 14 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
