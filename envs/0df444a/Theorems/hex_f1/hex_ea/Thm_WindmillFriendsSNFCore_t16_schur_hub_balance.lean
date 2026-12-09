-- Prove2me | Theorems.hex_f1.hex_ea.Thm_WindmillFriendsSNFCore_t16_schur_hub_balance
-- name    : WindmillFriendsSNFCore.t16_schur_hub_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:39:14.877289+00:00
-- url     : https://prove2.me/theorems/f1ea9fce-8912-58bb-9dbd-c32b5af9c82a
-- title:
--   T16 schur hub balance (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t16_schur_hub_balance` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L80-L80

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t16_schur_hub_balance (m : Nat) : 2 * m - (m + 1) + 1 = m ∨ m = 0 := by sorry
