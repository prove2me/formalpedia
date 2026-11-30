-- Prove2me | Theorems.hex_54.hex_97.Thm_mme_released_global_owner4_cell29_boundary_volume_bound
-- name    : mme_released_global_owner4_cell29_boundary_volume_bound
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T05:22:23.284691+00:00
-- url     : https://prove2.me/theorems/549757b7-8225-4695-9548-3b15e0931340
-- title:
--   Global owner 4 cell 29 has certified boundary volume
-- statement:
--   The actual global word count in the cyclically next free mode is identified with its released atom-row marginal, then checked against a rational mass table for each zero coordinate. Rational logarithm intervals certify homogeneous entropy plus the free-letter volume at denominator^5 scale. Physical aggregation, positive losses, and the main exponent theorem remain separate obligations.
-- source:
--   Released exact global atom rows and boundary entropy and letter-volume rates.

import Theorems.hex_13.hex_a2.Thm_mme_rational_boundary_volume_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Theorems.hex_ed.hex_13.Thm_mme_released_global_word_counts_row_marginal
import Definitions.hex_ef.hex_fd.Def_mme_recursive_yz_boundary_data
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed
open MME.ReleasedGlobal MME.RecursiveYZ.Boundary

theorem mme_released_global_owner4_cell29_boundary_volume_bound
    (z : Fin 3) (hz : ((shape 29).val z).val = 0) :
    (denominator : ℝ) ^ 5 * (((![0, 0, 29838417750] : Fin 3 → ℕ) z : ℝ) / 1000000000000) ≤
      massEntropy (fun w ↦ (wordCounts 4 (z + 1) (shapeEquiv 29) w : ℝ)) +
        (∑ w, (wordCounts 4 (z + 1) (shapeEquiv 29) w : ℝ) * (ones w : ℝ)) * Real.log 5 := by sorry
