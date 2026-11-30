-- Prove2me | Theorems.hex_5b.hex_97.Thm_mme_released_interior_owner2_cell32_normalized_child_bounds
-- name    : mme_released_interior_owner2_cell32_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T16:39:43.925215+00:00
-- url     : https://prove2.me/theorems/5b973b1f-d9dd-46e3-916b-aaaea2980afa
-- title:
--   Owner 2 parent 32 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_dd.hex_71.Thm_mme_released_interior_owner2_cell32_region0_boundary_volume_bound
import Theorems.hex_a8.hex_17.Thm_mme_released_interior_owner2_cell32_region2_boundary_volume_bound
import Theorems.hex_0e.hex_eb.Thm_mme_released_interior_owner2_cell32_region3_boundary_volume_bound
import Theorems.hex_34.hex_da.Thm_mme_released_interior_owner2_cell32_region5_boundary_volume_bound
import Theorems.hex_bd.hex_58.Thm_mme_released_interior_owner2_cell32_region0_112_weight_rate_bound
import Theorems.hex_02.hex_d3.Thm_mme_released_interior_owner2_cell32_region2_112_weight_rate_bound
import Theorems.hex_99.hex_9a.Thm_mme_released_interior_owner2_cell32_region3_112_weight_rate_bound
import Theorems.hex_ab.hex_24.Thm_mme_released_interior_owner2_cell32_region5_112_weight_rate_bound
import Theorems.hex_ce.hex_d8.Thm_mme_released_interior_zero_region_volume
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner2_cell32_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 32) → ℝ,
      (∑ c, q c) = (13458394757352866828636495665240871557 / 400000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 2 32 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 2 32 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 2 32).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 2 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 2 32).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 2 32 c.1 c.2 + ReleasedInterior.splitWeight 2 32 c.1
            (complement (ReleasedInterior.parent_total 32 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
