-- Prove2me | Theorems.hex_f1.hex_ea.Thm_RechtReHigherDegrees_detT_minus_one_exact
-- name    : RechtReHigherDegrees.detT_minus_one_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:27:13.647177+00:00
-- url     : https://prove2.me/theorems/f1ea0924-bb63-5366-8b9b-1b31af17b29d
-- title:
--   Det T minus one exact: Theorem 12: Exact symbolic identity det(T(n, lam)) - 1 = ((3 - lam)*n - 2) / ((n-1)(n-2))
-- statement:
--   Theorem 12: Exact symbolic identity det(T(n, lam)) - 1 = ((3 - lam)*n - 2) / ((n-1)(n-2)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.detT_minus_one_exact` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L163-L181

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.detT_minus_one_exact (n lam : Int) :
    detTNum n lam - detTDen n = (3 - lam) * n - 2 := by sorry
