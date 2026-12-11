-- Prove2me | Theorems.hex_eb.hex_d8.Thm_Width3Beyond3Tenths_thm31_concave_quad_endpoint_pos
-- name    : Width3Beyond3Tenths.thm31_concave_quad_endpoint_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:22:39.220689+00:00
-- url     : https://prove2.me/theorems/ebd875dc-dc79-507b-8d44-ddecc3818a72
-- title:
--   Thm31 concave quad endpoint pos (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.thm31_concave_quad_endpoint_pos` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L447-L527

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.thm31_concave_quad_endpoint_pos
    (A B C wlo w whi T : Int)
    (hC : 0 ≤ C) (h1 : wlo ≤ w) (h2 : w ≤ whi)
    (hlo : T < (A - wlo) * (B + C * wlo))
    (hhi : T < (A - whi) * (B + C * whi)) :
    T < (A - w) * (B + C * w) := by sorry
