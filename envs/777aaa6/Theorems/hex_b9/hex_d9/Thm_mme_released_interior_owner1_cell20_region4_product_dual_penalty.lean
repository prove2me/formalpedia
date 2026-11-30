-- Prove2me | Theorems.hex_b9.hex_d9.Thm_mme_released_interior_owner1_cell20_region4_product_dual_penalty
-- name    : mme_released_interior_owner1_cell20_region4_product_dual_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T12:42:21.477851+00:00
-- url     : https://prove2.me/theorems/b9d9f272-f183-48e6-95eb-eea9bb06475c
-- title:
--   Interior owner 1 cell 20 region 4 has a certified entropy penalty
-- statement:
--   A normalized positive rational product dual and kernel-checked logarithm enclosures bound the natural-log entropy penalty of the actual released split distribution. The main exponent bound remains a separate obligation.
-- source:
--   Released exact profile counts and normalized product-dual weights.

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

theorem mme_released_interior_owner1_cell20_region4_product_dual_penalty :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 20 =>
        (splitWeight 1 20 4 c : ℝ) / 1000000000000) ≤
          (400 / 1000000000 : ℝ) := by sorry
