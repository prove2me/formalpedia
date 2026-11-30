-- Prove2me | Theorems.hex_9e.hex_ae.Thm_mme_released_interior_owner2_cell27_region2_product_dual_penalty
-- name    : mme_released_interior_owner2_cell27_region2_product_dual_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T15:42:14.854987+00:00
-- url     : https://prove2.me/theorems/9eaecc6a-0bdf-41af-95ee-18033d4bde88
-- title:
--   Interior owner 2 cell 27 region 2 has a certified entropy penalty
-- statement:
--   A normalized positive rational product dual and kernel-checked logarithm enclosures bound the natural-log entropy penalty of the actual released split distribution. The main exponent bound remains a separate obligation.
-- source:
--   Released exact profile counts and normalized product-dual weights.

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

theorem mme_released_interior_owner2_cell27_region2_product_dual_penalty :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 27 =>
        (splitWeight 2 27 2 c : ℝ) / 1000000000000) ≤
          (1649 / 1000000000 : ℝ) := by sorry
