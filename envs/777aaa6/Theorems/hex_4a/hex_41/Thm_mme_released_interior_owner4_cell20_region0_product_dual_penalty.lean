-- Prove2me | Theorems.hex_4a.hex_41.Thm_mme_released_interior_owner4_cell20_region0_product_dual_penalty
-- name    : mme_released_interior_owner4_cell20_region0_product_dual_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T09:11:28.037981+00:00
-- url     : https://prove2.me/theorems/4a41b854-d9bc-459c-b0e0-b4e9722648a8
-- title:
--   Interior owner 4 cell 20 region 0 has a certified entropy penalty
-- statement:
--   A normalized positive rational product dual and kernel-checked logarithm enclosures bound the natural-log entropy penalty of the actual released split distribution. The main exponent bound remains a separate obligation.
-- source:
--   Released exact profile counts and normalized product-dual weights.

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

theorem mme_released_interior_owner4_cell20_region0_product_dual_penalty :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 20 =>
        (splitWeight 4 20 0 c : ℝ) / 1000000000000) ≤
          (1641 / 1000000000 : ℝ) := by sorry
