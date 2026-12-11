-- Prove2me | Theorems.hex_ef.hex_fa.Thm_Width3Beyond3Tenths_thm36_s5_global_D2_minus_Z_pos
-- name    : Width3Beyond3Tenths.thm36_s5_global_D2_minus_Z_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:22:56.748131+00:00
-- url     : https://prove2.me/theorems/effa950f-cb2b-58be-8da0-4b6b8418e319
-- title:
--   Thm36 s5 global D2 minus Z pos (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.thm36_s5_global_D2_minus_Z_pos` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L583-L592

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.thm36_s5_global_D2_minus_Z_pos
    (S d u : Int) (hS : 0 < S) (hd0 : 0 ≤ d) (hd : 50000 * d ≤ 15221 * S) (hu1 : u ≤ S) :
    0 < (S - 2 * d) * S - d * u := by sorry
