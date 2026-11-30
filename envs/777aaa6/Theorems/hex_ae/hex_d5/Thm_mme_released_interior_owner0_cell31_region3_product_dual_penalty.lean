-- Prove2me | Theorems.hex_ae.hex_d5.Thm_mme_released_interior_owner0_cell31_region3_product_dual_penalty
-- name    : mme_released_interior_owner0_cell31_region3_product_dual_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T12:38:28.983694+00:00
-- url     : https://prove2.me/theorems/aed59c65-a2ff-42b0-850b-b7c62ffd90c2
-- title:
--   Interior owner 0 cell 31 region 3 has a certified entropy penalty
-- statement:
--   A normalized positive rational product dual and kernel-checked logarithm enclosures bound the natural-log entropy penalty of the actual released split distribution. The main exponent bound remains a separate obligation.
-- source:
--   Released exact profile counts and normalized product-dual weights.

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

theorem mme_released_interior_owner0_cell31_region3_product_dual_penalty :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 31 =>
        (splitWeight 0 31 3 c : ℝ) / 1000000000000) ≤
          (1 / 1000000000 : ℝ) := by sorry
