-- Prove2me | Theorems.hex_f7.hex_30.Thm_RechtReComplete45_c4_strictly_gt_quarter_all_n
-- name    : RechtReComplete45.c4_strictly_gt_quarter_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:55:55.687045+00:00
-- url     : https://prove2.me/theorems/f73078b9-439f-5939-a9f0-fbfd1698e7fb
-- title:
--   C4 strictly gt quarter all n (ARR-2026-5YG0TT1H3V9EP97Z)
-- statement:
--   Formalized theorem `RechtReComplete45.c4_strictly_gt_quarter_all_n` from **Complete Resolution of the Degree-4 Recht-Re Noncommutative Arithmetic-Geometric Mean Conjecture, Exact Phase Transition n_*(5) = 6, and Globally Sharp Lower Constants** (`ARR-2026-5YG0TT1H3V9EP97Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RechtReComplete45.lean` (`ARR-2026-5YG0TT1H3V9EP97Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of the Degree-4 Recht-Re Noncommutative Arithmetic-Geometric Mean Conjecture, Exact Phase Transition n_*(5) = 6, and Globally Sharp Lower Co", AIRR.SCIENCE record ARR-2026-5YG0TT1H3V9EP97Z, https://airr.science/papers/ARR-2026-5YG0TT1H3V9EP97Z/ — src/lean/RechtReComplete45.lean#L144-L163

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem RechtReComplete45.c4_strictly_gt_quarter_all_n (n : Int) (hn : n ≥ 4) : c4Den n < 4 * c4Num n := by sorry
