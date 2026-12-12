-- Prove2me | Theorems.hex_e6.hex_96.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm45_s8a_order_ideal_algebra
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm45_s8a_order_ideal_algebra
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:45:04.539453+00:00
-- url     : https://prove2.me/theorems/e69636f2-3865-54d5-a727-ef51e3247fdb
-- title:
--   Thm45 s8a order ideal algebra: Theorem 45 (Exact S8a Order-Ideal Removal Algebra):
-- statement:
--   Theorem 45 (Exact S8a Order-Ideal Removal Algebra):
--       (1-q)*qbc + (q - (1-q)*z)*y + (1-q)*(y + qbc) = y + (1-q)*(2*qbc - z*y).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm45_s8a_order_ideal_algebra` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L888-L903

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm45_s8a_order_ideal_algebra (q z y qbc : Int) :
    (1 - q) * qbc + (q - (1 - q) * z) * y + (1 - q) * (y + qbc)
    = y + (1 - q) * (2 * qbc - z * y) := by sorry
