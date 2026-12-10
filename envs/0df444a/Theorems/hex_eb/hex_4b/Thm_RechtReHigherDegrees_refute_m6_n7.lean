-- Prove2me | Theorems.hex_eb.hex_4b.Thm_RechtReHigherDegrees_refute_m6_n7
-- name    : RechtReHigherDegrees.refute_m6_n7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:25:53.624764+00:00
-- url     : https://prove2.me/theorems/eb4ba8ab-1fe7-578d-ab40-f6ea92186c5f
-- title:
--   Refute m6 n7: Theorem 3: Exact rational refutation at (m=6, n=7, lam=9/4): f_{6,7}(9/4) < -1 (beats Zhong 2026!)
-- statement:
--   Theorem 3: Exact rational refutation at (m=6, n=7, lam=9/4): f_{6,7}(9/4) < -1 (beats Zhong 2026!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.refute_m6_n7` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L89-L94

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.refute_m6_n7 :
    validFamily 7 9 4 ∧
    transferDen 6 7 4 > 0 ∧
    transferNum 6 7 9 4 < -transferDen 6 7 4 := by sorry
