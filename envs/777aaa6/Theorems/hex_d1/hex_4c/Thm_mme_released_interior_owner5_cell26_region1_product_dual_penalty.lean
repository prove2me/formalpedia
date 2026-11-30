-- Prove2me | Theorems.hex_d1.hex_4c.Thm_mme_released_interior_owner5_cell26_region1_product_dual_penalty
-- name    : mme_released_interior_owner5_cell26_region1_product_dual_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T17:11:25.121862+00:00
-- url     : https://prove2.me/theorems/d14cfcce-0302-42f8-a589-3136f90e59e5
-- title:
--   Interior owner 5 cell 26 region 1 has a certified entropy penalty
-- statement:
--   A normalized positive rational product dual and kernel-checked logarithm enclosures bound the natural-log entropy penalty of the actual released split distribution. The main exponent bound remains a separate obligation.
-- source:
--   Released exact profile counts and normalized product-dual weights.

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

theorem mme_released_interior_owner5_cell26_region1_product_dual_penalty :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 26 =>
        (splitWeight 5 26 1 c : ℝ) / 1000000000000) ≤
          (1564 / 1000000000 : ℝ) := by sorry
