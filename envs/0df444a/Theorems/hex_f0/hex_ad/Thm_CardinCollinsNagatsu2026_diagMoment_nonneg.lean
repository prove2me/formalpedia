-- Prove2me | Theorems.hex_f0.hex_ad.Thm_CardinCollinsNagatsu2026_diagMoment_nonneg
-- name    : CardinCollinsNagatsu2026.diagMoment_nonneg
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:26:29.93812+00:00
-- url     : https://prove2.me/theorems/f0adf240-dd40-5fa5-946b-65afe824f115
-- title:
--   a_k(N) >= 0
-- statement:
--   For k <= N, the singleton coefficient a_k(N) is nonnegative.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4.1 (Singleton blocks and the transition)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem diagMoment_nonneg (N k : ℕ) (hk : k ≤ N) : 0 ≤ diagMoment N k := by sorry

end CardinCollinsNagatsu2026
