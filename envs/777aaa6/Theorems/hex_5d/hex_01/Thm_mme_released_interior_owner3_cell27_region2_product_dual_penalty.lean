-- Prove2me | Theorems.hex_5d.hex_01.Thm_mme_released_interior_owner3_cell27_region2_product_dual_penalty
-- name    : mme_released_interior_owner3_cell27_region2_product_dual_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T16:28:09.979931+00:00
-- url     : https://prove2.me/theorems/5d010e89-d609-40e2-983a-f80fc37e5f4d
-- title:
--   Interior owner 3 cell 27 region 2 has a certified entropy penalty
-- statement:
--   A normalized positive rational product dual and kernel-checked logarithm enclosures bound the natural-log entropy penalty of the actual released split distribution. The main exponent bound remains a separate obligation.
-- source:
--   Released exact profile counts and normalized product-dual weights.

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

theorem mme_released_interior_owner3_cell27_region2_product_dual_penalty :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 27 =>
        (splitWeight 3 27 2 c : ℝ) / 1000000000000) ≤
          (431 / 1000000000 : ℝ) := by sorry
