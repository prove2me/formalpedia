-- Prove2me | Theorems.hex_f7.hex_0e.Thm_RechtReHigherDegrees_refute_m8_n13
-- name    : RechtReHigherDegrees.refute_m8_n13
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:26:36.986907+00:00
-- url     : https://prove2.me/theorems/f70eec79-dd04-5c78-a12b-fb187237ae21
-- title:
--   Refute m8 n13: Theorem 8: Exact rational refutation at (m=8, n=13, lam=27/10): f_{8,13}(27/10) < -1 (beats Zhong's n<=10!)
-- statement:
--   Theorem 8: Exact rational refutation at (m=8, n=13, lam=27/10): f_{8,13}(27/10) < -1 (beats Zhong's n<=10!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.refute_m8_n13` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L125-L130

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.refute_m8_n13 :
    validFamily 13 27 10 ∧
    transferDen 8 13 10 > 0 ∧
    transferNum 8 13 27 10 < -transferDen 8 13 10 := by sorry
