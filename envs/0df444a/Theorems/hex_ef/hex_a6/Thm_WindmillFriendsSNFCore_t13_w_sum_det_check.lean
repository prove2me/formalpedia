-- Prove2me | Theorems.hex_ef.hex_a6.Thm_WindmillFriendsSNFCore_t13_w_sum_det_check
-- name    : WindmillFriendsSNFCore.t13_w_sum_det_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:38:55.967226+00:00
-- url     : https://prove2.me/theorems/efa6c5c7-90b4-56f7-8ff3-0ced38fbceb6
-- title:
--   T13 w sum det check (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t13_w_sum_det_check` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L71-L71

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t13_w_sum_det_check (t : Nat) : (t + 1) + (t - 1) = 2 * t ∨ t = 0 := by sorry
