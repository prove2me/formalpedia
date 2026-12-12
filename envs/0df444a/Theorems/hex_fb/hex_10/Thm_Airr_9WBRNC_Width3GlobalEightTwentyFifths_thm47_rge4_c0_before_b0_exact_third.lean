-- Prove2me | Theorems.hex_fb.hex_10.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm47_rge4_c0_before_b0_exact_third
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm47_rge4_c0_before_b0_exact_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:45:15.937086+00:00
-- url     : https://prove2.me/theorems/fb10a691-d413-5ffa-b8f9-ebf57a86d2de
-- title:
--   Thm47 rge4 c0 before b0 exact third: Theorem 47 (Exact 1/3 Closure for r >= 4 and r' >= 4 in the c0 <_pi b0 Branch):
-- statement:
--   Theorem 47 (Exact 1/3 Closure for r >= 4 and r' >= 4 in the c0 <_pi b0 Branch):
--       For any q = n/D in [0, 1/3] (0 <= n, 3*n <= D, D > 0), the cleared numerator of
--       1 - (1/3)/(1-q) - (5/4)*(1/3-q)/(1-q) - (1/3)/(1 + (5/4)*(1/3-q))
--       equals D^2 + 18*D*n - 15*n^2 > 0 strictly on the entire closed interval [0, 1/3]!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm47_rge4_c0_before_b0_exact_third` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L981-L1011

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm47_rge4_c0_before_b0_exact_third (n D : Int)
    (hD : 0 < D) (hn0 : 0 ≤ n) (hn3 : 3 * n ≤ D) :
    (D + n) * (17 * D - 15 * n) - 16 * D * (D - n) = D * D + 18 * D * n - 15 * n * n ∧
    0 < D * D + 18 * D * n - 15 * n * n := by sorry
