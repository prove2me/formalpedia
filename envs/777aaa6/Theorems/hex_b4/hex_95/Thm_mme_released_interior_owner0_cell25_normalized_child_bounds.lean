-- Prove2me | Theorems.hex_b4.hex_95.Thm_mme_released_interior_owner0_cell25_normalized_child_bounds
-- name    : mme_released_interior_owner0_cell25_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T07:41:10.785372+00:00
-- url     : https://prove2.me/theorems/b4950acf-f653-4c43-80eb-17800a3618e2
-- title:
--   Owner 0 parent 25 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_53.hex_9d.Thm_mme_released_interior_owner0_cell25_region0_boundary_volume_bound
import Theorems.hex_19.hex_a5.Thm_mme_released_interior_owner0_cell25_region1_boundary_volume_bound
import Theorems.hex_be.hex_ef.Thm_mme_released_interior_owner0_cell25_region2_boundary_volume_bound
import Theorems.hex_69.hex_94.Thm_mme_released_interior_owner0_cell25_region0_112_weight_rate_bound
import Theorems.hex_91.hex_87.Thm_mme_released_interior_owner0_cell25_region1_112_weight_rate_bound
import Theorems.hex_13.hex_45.Thm_mme_released_interior_owner0_cell25_region2_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner0_cell25_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 25) → ℝ,
      (∑ c, q c) = (65642435443878275449957693952495410559 / 2000000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 0 25 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 0 25 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 0 25).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 0 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 0 25).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 0 25 c.1 c.2 + ReleasedInterior.splitWeight 0 25 c.1
            (complement (ReleasedInterior.parent_total 25 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
