-- Prove2me | Theorems.hex_24.hex_a5.Thm_mme_released_interior_owner1_cell15_normalized_child_bounds
-- name    : mme_released_interior_owner1_cell15_normalized_child_bounds
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T11:06:48.100862+00:00
-- url     : https://prove2.me/theorems/24a5644f-2510-43da-8a97-f162f0fac492
-- title:
--   Owner 1 parent 15 has a complete normalized child table
-- statement:
--   An explicit function on all actual child cells has the stated exact rational sum. Every boundary free mode and every interior grade-two mode satisfies its actual normalized entropy and dimension rate bound. Zero-mass regions are included. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Theorems.hex_aa.hex_ff.Thm_mme_released_interior_owner1_cell15_region0_boundary_volume_bound
import Theorems.hex_06.hex_d3.Thm_mme_released_interior_owner1_cell15_region1_boundary_volume_bound
import Theorems.hex_9e.hex_9b.Thm_mme_released_interior_owner1_cell15_region2_boundary_volume_bound
import Theorems.hex_54.hex_93.Thm_mme_released_interior_owner1_cell15_region3_boundary_volume_bound
import Theorems.hex_4c.hex_9c.Thm_mme_released_interior_owner1_cell15_region4_boundary_volume_bound
import Theorems.hex_07.hex_f1.Thm_mme_released_interior_owner1_cell15_region5_boundary_volume_bound
import Theorems.hex_fa.hex_fd.Thm_mme_released_interior_owner1_cell15_region0_112_weight_rate_bound
import Theorems.hex_2e.hex_1c.Thm_mme_released_interior_owner1_cell15_region1_112_weight_rate_bound
import Theorems.hex_3e.hex_cc.Thm_mme_released_interior_owner1_cell15_region2_112_weight_rate_bound
import Theorems.hex_29.hex_e4.Thm_mme_released_interior_owner1_cell15_region3_112_weight_rate_bound
import Theorems.hex_e1.hex_d4.Thm_mme_released_interior_owner1_cell15_region4_112_weight_rate_bound
import Theorems.hex_9f.hex_c2.Thm_mme_released_interior_owner1_cell15_region5_112_weight_rate_bound
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed MME.RecursiveYZ
open MME.RegionRealization MME.CompleteSplit MME.RecursiveYZ.Boundary

theorem mme_released_interior_owner1_cell15_normalized_child_bounds :
    ∃ q : Cell 4 6 (ReleasedInterior.parent 15) → ℝ,
      (∑ c, q c) = (10485397726755121510974571489542102659 / 500000000000000000000000000000000000 : ℝ) ∧
      (∀ c z, (c.2.val z).val = 0 →
        (denominator : ℝ) ^ 4 * q c ≤ 6 * (3952233 / 5000000 : ℝ) *
          (massEntropy (fun w ↦ (ReleasedInterior.integerProfile 1 15 (z + 1) c w : ℝ)) +
            (∑ w, (ReleasedInterior.integerProfile 1 15 (z + 1) c w : ℝ) * (ones w : ℝ)) * Real.log 5)) ∧
      (∀ c z, (∀ i : Fin 3, (c.2.val i).val = if i = z then 2 else 1) →
        let p : ℝ := ((((ReleasedInterior.seed 1 15).children.find?
          (fun a => a.1 == c.1.val && a.2.1 == ReleasedInterior.sourceShape 1 c.2)).getD (0, [], 0)).2.2 : ℝ) / denominator
        q c ≤ (((ReleasedInterior.seed 1 15).region.getD c.1.val 0 : ℝ) / denominator *
          ((ReleasedInterior.splitWeight 1 15 c.1 c.2 + ReleasedInterior.splitWeight 1 15 c.1
            (complement (ReleasedInterior.parent_total 15 c.1) c.2) : ℕ) : ℝ) / denominator / 2) *
          (4 * (entropy ![p, p, 1 - 2 * p] + 2 * Real.log 2) +
            24 * (1 - p) * (3952233 / 5000000 : ℝ) * Real.log 5)) := by sorry
