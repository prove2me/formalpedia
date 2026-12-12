-- Prove2me | Theorems.hex_fb.hex_84.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_quad_concave_pos_0H
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.quad_concave_pos_0H
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:47:00.752637+00:00
-- url     : https://prove2.me/theorems/fb84bd71-a8c4-5fa1-81ed-9336374d43fd
-- title:
--   Quad concave pos 0 H: Helper: Concave quadratic `f(t) = a0 + a1*t - a2*t^2` (with `a2 >= 0`) on `[0, H]` (`H > 0`):
-- statement:
--   Helper: Concave quadratic `f(t) = a0 + a1*t - a2*t^2` (with `a2 >= 0`) on `[0, H]` (`H > 0`):
--       if `f(0) > 0` and `f(H) > 0`, then `f(t) > 0` for all `0 <= t <= H`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.quad_concave_pos_0H` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1395-L1434

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.quad_concave_pos_0H (a0 a1 a2 H t : Int)
    (hH : 0 < H) (ha2 : 0 ≤ a2) (ht0 : 0 ≤ t) (htH : t ≤ H)
    (hf0 : 0 < a0) (hfH : 0 < a0 + a1 * H - a2 * (H * H)) :
    0 < a0 + a1 * t - a2 * (t * t) := by sorry
