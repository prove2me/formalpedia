-- Prove2me | Theorems.hex_e3.hex_ee.Thm_RechtReComplete45_evalPoly_nonneg
-- name    : RechtReComplete45.evalPoly_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:55:07.251528+00:00
-- url     : https://prove2.me/theorems/e3ee8bc4-b35a-5a82-b85a-0487844efb8b
-- title:
--   Eval Poly nonneg: If every coefficient of P(n_0 + y) is >= 0, then P(n_0 + y) >= 0 for all y >= 0
-- statement:
--   If every coefficient of P(n_0 + y) is >= 0, then P(n_0 + y) >= 0 for all y >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReComplete45.evalPoly_nonneg` from `src/lean/RechtReComplete45.lean` (`ARR-2026-5YG0TT1H3V9EP97Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of the Degree-4 Recht-Re Noncommutative Arithmetic-Geometric Mean Conjecture, Exact Phase Transition n_*(5) = 6, and Globally Sharp Lower Co", AIRR.SCIENCE record ARR-2026-5YG0TT1H3V9EP97Z, https://airr.science/papers/ARR-2026-5YG0TT1H3V9EP97Z/ — src/lean/RechtReComplete45.lean#L296-L306

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem RechtReComplete45.evalPoly_nonneg (cs : List Int) (y : Int) (hy : y ≥ 0)
    (hcs : ∀ c ∈ cs, c ≥ 0) : evalPoly cs y ≥ 0 := by sorry
