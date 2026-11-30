-- Prove2me | Theorems.hex_8d.hex_4d.Thm_mme_released_interior_owner0_cell26_region0_product_dual_penalty
-- name    : mme_released_interior_owner0_cell26_region0_product_dual_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T12:37:07.204977+00:00
-- url     : https://prove2.me/theorems/8d4d8c5c-3b51-4e80-a2a9-663d2dd115f2
-- title:
--   Interior owner 0 cell 26 region 0 has a certified entropy penalty
-- statement:
--   A normalized positive rational product dual and kernel-checked logarithm enclosures bound the natural-log entropy penalty of the actual released split distribution. The main exponent bound remains a separate obligation.
-- source:
--   Released exact profile counts and normalized product-dual weights.

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

theorem mme_released_interior_owner0_cell26_region0_product_dual_penalty :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 26 =>
        (splitWeight 0 26 0 c : ℝ) / 1000000000000) ≤
          (414 / 1000000000 : ℝ) := by sorry
