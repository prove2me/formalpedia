-- Prove2me | Theorems.hex_f9.hex_7b.Thm_RechtReHigherDegrees_refute_upper_m20_n20
-- name    : RechtReHigherDegrees.refute_upper_m20_n20
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:26:49.742379+00:00
-- url     : https://prove2.me/theorems/f97b97f0-dd09-5d0d-a4d8-18e396e7a6d9
-- title:
--   Refute upper m20 n20: Theorem 9: FIRST EXPLICIT UPPER-BOUND REFUTATION at (m=20, n=20, lam=11/4):
-- statement:
--   Theorem 9: FIRST EXPLICIT UPPER-BOUND REFUTATION at (m=20, n=20, lam=11/4):
--       f_{20,20}(11/4) > +1 strictly (in fact > 1038/1000)! Proved directly by kernel reduction.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.refute_upper_m20_n20` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L134-L141

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.refute_upper_m20_n20 :
    validFamily 20 11 4 ∧
    transferDen 20 20 4 > 0 ∧
    transferNum 20 20 11 4 > transferDen 20 20 4 ∧
    transferNum 20 20 11 4 * 1000 > transferDen 20 20 4 * 1038 := by sorry
