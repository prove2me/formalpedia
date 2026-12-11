-- Prove2me | Theorems.hex_e6.hex_94.Thm_Width3Beyond3Tenths_thm29_s7_endpoint_Bmax_pos
-- name    : Width3Beyond3Tenths.thm29_s7_endpoint_Bmax_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:22:27.39337+00:00
-- url     : https://prove2.me/theorems/e6946510-ce48-5024-a201-9928697b2f33
-- title:
--   Thm29 s7 endpoint Bmax pos (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.thm29_s7_endpoint_Bmax_pos` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L350-L415

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.thm29_s7_endpoint_Bmax_pos
    (S d q : Int) (hS : 0 < S) (hq0 : 0 ≤ q) (hqd : q ≤ d) (hd : 10000 * d ≤ 3045 * S) :
    0 < (2 * S - 5 * d + q) * (S - q + d) - 2 * d * (S - q) := by sorry
