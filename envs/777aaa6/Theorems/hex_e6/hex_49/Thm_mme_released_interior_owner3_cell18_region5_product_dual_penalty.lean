-- Prove2me | Theorems.hex_e6.hex_49.Thm_mme_released_interior_owner3_cell18_region5_product_dual_penalty
-- name    : mme_released_interior_owner3_cell18_region5_product_dual_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T16:12:19.070074+00:00
-- url     : https://prove2.me/theorems/e649c8fd-3cec-4e1c-97d7-d47e1c6e901f
-- title:
--   Interior owner 3 cell 18 region 5 has a certified entropy penalty
-- statement:
--   A normalized positive rational product dual and kernel-checked logarithm enclosures bound the natural-log entropy penalty of the actual released split distribution. The main exponent bound remains a separate obligation.
-- source:
--   Released exact profile counts and normalized product-dual weights.

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

theorem mme_released_interior_owner3_cell18_region5_product_dual_penalty :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 18 =>
        (splitWeight 3 18 5 c : ℝ) / 1000000000000) ≤
          (1 / 1000000000 : ℝ) := by sorry
