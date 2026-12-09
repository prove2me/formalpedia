-- Prove2me | Theorems.hex_ea.hex_9a.Thm_WindmillFriendsSNFCore_t09_a_minor_gcd
-- name    : WindmillFriendsSNFCore.t09_a_minor_gcd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:38:29.948671+00:00
-- url     : https://prove2.me/theorems/ea9a6f96-7e78-5105-ab39-26a91b5709dd
-- title:
--   T09 a minor gcd (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t09_a_minor_gcd` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L60-L61

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t09_a_minor_gcd (m : Nat) (hm : m >= 2) :
    (2 * m - 1) - 2 * (m - 1) = 1 := by sorry
