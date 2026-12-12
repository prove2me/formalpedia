-- Prove2me | Theorems.hex_fb.hex_58.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm65_s52_a0_beats_c1_exact_third
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm65_s52_a0_beats_c1_exact_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:47:48.265805+00:00
-- url     : https://prove2.me/theorems/fb58724f-5e0c-57bf-97f2-9b3d1797f6ad
-- title:
--   Thm65 s52 a0 beats c1 exact third: Theorem 65 (Unconditional S5-2 Ordering a0~ <_pi c1 at d <= 1/3):
-- statement:
--   Theorem 65 (Unconditional S5-2 Ordering a0~ <_pi c1 at d <= 1/3):
--       For any z' = zn/D in [0, 1/2] and y' = yn/D in [0, (1+z')/(3(1+2z'))] (forced by H0),
--       the cleared lower bound on 3*(1+z')*Pr_P(a0~ < c1) strictly exceeds (1+z'):
--         3*(D - zn - yn)*(D*(D + 2*zn) + yn*(D + 3*zn)) > D*D*(D + zn).
--       Hence Pr_P(a0~ < c1) > 1/3 >= d unconditionally across all of S5-2, forcing a0~ <_pi c1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm65_s52_a0_beats_c1_exact_third` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1436-L1682

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm65_s52_a0_beats_c1_exact_third (D zn yn : Int)
    (hD : 0 < D) (hzn0 : 0 ≤ zn) (hzn_hi : 2 * zn ≤ D)
    (hyn0 : 0 ≤ yn) (hyn_hi : 3 * (D + 2 * zn) * yn ≤ D * (D + zn)) :
    D * D * (D + zn) < 3 * (D - zn - yn) * (D * (D + 2 * zn) + yn * (D + 3 * zn)) := by sorry
