-- Prove2me | Theorems.hex_ec.hex_25.Thm_RechtReHigherDegrees_refute_m7_n7
-- name    : RechtReHigherDegrees.refute_m7_n7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:26:03.940158+00:00
-- url     : https://prove2.me/theorems/ec25da20-2c38-5ad0-997c-01cf39b5d252
-- title:
--   Refute m7 n7: Theorem 4: Exact rational refutation at (m=7, n=7, lam=2): f_{7,7}(2) = -337/216 < -1
-- statement:
--   Theorem 4: Exact rational refutation at (m=7, n=7, lam=2): f_{7,7}(2) = -337/216 < -1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.refute_m7_n7` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L96-L102

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.refute_m7_n7 :
    validFamily 7 2 1 ∧
    transferDen 7 7 1 > 0 ∧
    transferNum 7 7 2 1 * 216 = transferDen 7 7 1 * (-337) ∧
    transferNum 7 7 2 1 < -transferDen 7 7 1 := by sorry
