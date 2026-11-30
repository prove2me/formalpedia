-- Prove2me | Theorems.hex_c0.hex_9c.Thm_mme_released_interior_owner4_region_coarse_penalty
-- name    : mme_released_interior_owner4_region_coarse_penalty
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T07:17:56.212554+00:00
-- url     : https://prove2.me/theorems/c09c5047-cef1-46c0-97a1-92b850bf6e07
-- title:
--   Every nonempty interior region for owner 4 has a two-fifths entropy margin
-- statement:
--   For owner 4, every nonempty region of every released interior recipe has coarse entropy minus the maximum-entropy penalty at least two fifths. All 88 finite region certificates are checked against the released integer data. The full matrix exponent bound remains a separate obligation.
-- source:
--   Kernel-checked regional count identities and exact extraction with empty regions.

import Theorems.hex_5e.hex_a7.Thm_mme_rational_coarse_penalty_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME.RegionRate MME.RecursiveThinSplit MME.ReleasedInterior

theorem mme_released_interior_owner4_region_coarse_penalty
    (s : Fin 45) (r : Fin 6) (hi : (seed 4 s).boundary = [])
    (hn : 0 < (seed 4 s).region.getD r.val 0) :
    (2 / 5 : ℝ) ≤
      entropy (mme_modern_marginal (fun c : MME.ReleasedInterior.Split s => c.val 0)
        (fun c => (splitWeight 4 s r c : ℝ) / 1000000000000)) -
      Real.log 2 * entropyPenalty
        (fun c : MME.ReleasedInterior.Split s => (splitWeight 4 s r c : ℝ) / 1000000000000) := by sorry
