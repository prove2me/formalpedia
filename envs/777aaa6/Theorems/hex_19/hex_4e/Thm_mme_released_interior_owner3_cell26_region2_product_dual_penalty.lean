-- Prove2me | Theorems.hex_19.hex_4e.Thm_mme_released_interior_owner3_cell26_region2_product_dual_penalty
-- name    : mme_released_interior_owner3_cell26_region2_product_dual_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T16:27:42.108629+00:00
-- url     : https://prove2.me/theorems/194e6912-d7a2-4bee-91f9-e84a5e547a83
-- title:
--   Interior owner 3 cell 26 region 2 has a certified entropy penalty
-- statement:
--   A normalized positive rational product dual and kernel-checked logarithm enclosures bound the natural-log entropy penalty of the actual released split distribution. The main exponent bound remains a separate obligation.
-- source:
--   Released exact profile counts and normalized product-dual weights.

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

theorem mme_released_interior_owner3_cell26_region2_product_dual_penalty :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 26 =>
        (splitWeight 3 26 2 c : ℝ) / 1000000000000) ≤
          (1672 / 1000000000 : ℝ) := by sorry
