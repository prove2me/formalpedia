-- Prove2me | Theorems.hex_71.hex_d6.Thm_mme_released_interior_owner5_cell20_region1_product_dual_penalty
-- name    : mme_released_interior_owner5_cell20_region1_product_dual_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T17:11:12.839511+00:00
-- url     : https://prove2.me/theorems/71d6b31d-1a26-4509-94c6-65f5c81aed6e
-- title:
--   Interior owner 5 cell 20 region 1 has a certified entropy penalty
-- statement:
--   A normalized positive rational product dual and kernel-checked logarithm enclosures bound the natural-log entropy penalty of the actual released split distribution. The main exponent bound remains a separate obligation.
-- source:
--   Released exact profile counts and normalized product-dual weights.

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

theorem mme_released_interior_owner5_cell20_region1_product_dual_penalty :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 20 =>
        (splitWeight 5 20 1 c : ℝ) / 1000000000000) ≤
          (407 / 1000000000 : ℝ) := by sorry
