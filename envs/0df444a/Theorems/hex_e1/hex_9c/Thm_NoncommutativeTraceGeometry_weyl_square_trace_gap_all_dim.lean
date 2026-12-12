-- Prove2me | Theorems.hex_e1.hex_9c.Thm_NoncommutativeTraceGeometry_weyl_square_trace_gap_all_dim
-- name    : NoncommutativeTraceGeometry.weyl_square_trace_gap_all_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:14:16.381353+00:00
-- url     : https://prove2.me/theorems/e19c841d-f2b2-5d4c-a4e7-99d0b1d80ee8
-- title:
--   Weyl square trace gap all dim: Theorem 5.1(a3): All-dimension Weyl log-majorization square-trace commutator deficit,
-- statement:
--   Theorem 5.1(a3): All-dimension Weyl log-majorization square-trace commutator deficit,
--       derived directly for arbitrary finite singular-value and eigenvalue lists via
--       `weyl_e2_sum_expansion_list`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NoncommutativeTraceGeometry.weyl_square_trace_gap_all_dim` from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L455-L467

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.weyl_square_trace_gap_all_dim
    (sigmas lambdas : List Int) (commSq : Int)
    (hComm : 2 * (sumSqInt sigmas - sumSqInt lambdas) = commSq)
    (hWeyl : elemSym2 lambdas ≤ elemSym2 sigmas) :
    2 * ((sumInt sigmas) ^ 2 - (sumInt lambdas) ^ 2)
      = commSq + 4 * (elemSym2 sigmas - elemSym2 lambdas) ∧
    commSq ≤ 2 * ((sumInt sigmas) ^ 2 - (sumInt lambdas) ^ 2) := by sorry
