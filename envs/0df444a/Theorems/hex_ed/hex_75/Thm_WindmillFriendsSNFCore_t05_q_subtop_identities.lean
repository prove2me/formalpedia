-- Prove2me | Theorems.hex_ed.hex_75.Thm_WindmillFriendsSNFCore_t05_q_subtop_identities
-- name    : WindmillFriendsSNFCore.t05_q_subtop_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:37:55.050994+00:00
-- url     : https://prove2.me/theorems/ed75e082-6782-512f-a8a7-b91e60a322eb
-- title:
--   T05 q subtop identities (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t05_q_subtop_identities` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L24-L28

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t05_q_subtop_identities :
    (2 - 1) * (2 * 2 - 1) = 3 ∧
    (3 - 1) * (2 * 3 - 1) = 10 ∧
    (4 - 1) * (2 * 4 - 1) = 21 ∧
    (5 - 1) * (2 * 5 - 1) = 36 := by sorry
