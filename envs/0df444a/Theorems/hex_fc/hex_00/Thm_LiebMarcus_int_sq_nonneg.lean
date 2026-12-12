-- Prove2me | Theorems.hex_fc.hex_00.Thm_LiebMarcus_int_sq_nonneg
-- name    : LiebMarcus.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:35:42.43926+00:00
-- url     : https://prove2.me/theorems/fc000339-0e32-595a-8f34-2f5fe0d5b12b
-- title:
--   Int sq nonneg (ARR-2026-2QFNHA1BMR8MTBCX)
-- statement:
--   Formalized theorem `LiebMarcus.int_sq_nonneg` from **An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope** (`ARR-2026-2QFNHA1BMR8MTBCX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L43-L49

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
