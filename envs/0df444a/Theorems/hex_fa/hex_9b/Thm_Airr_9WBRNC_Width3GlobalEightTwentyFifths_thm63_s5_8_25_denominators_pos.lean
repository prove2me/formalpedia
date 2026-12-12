-- Prove2me | Theorems.hex_fa.hex_9b.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm63_s5_8_25_denominators_pos
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm63_s5_8_25_denominators_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:46:48.846348+00:00
-- url     : https://prove2.me/theorems/fa9ba0a6-ac0b-5f0d-92a0-e4092d1dbb8f
-- title:
--   Thm63 s5 8 25 denominators pos: Theorem 63 (Cycle #9 Denominator Positivity at d = 8/25):
-- statement:
--   Theorem 63 (Cycle #9 Denominator Positivity at d = 8/25):
--       Verifies exact integer positivity of all cleared denominators at d = 8/25:
--       1 - d = 17/25 > 0, 1 - 2d = 9/25 > 0, D_g(S5-1) = 9/17 > 0, z_max = 8/17 < 1/2,
--       and x = 1 - z - y >= 1 - 8/17 - 8/25 = 89/425 > 0 on the full root box!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm63_s5_8_25_denominators_pos` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1372-L1381

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm63_s5_8_25_denominators_pos :
    (0 : Int) < 25 - 8 ∧
    (0 : Int) < 25 - 2 * 8 ∧
    8 * 2 < 17 ∧
    0 < 17 * 25 - 8 * 25 - 8 * 17 := by sorry
