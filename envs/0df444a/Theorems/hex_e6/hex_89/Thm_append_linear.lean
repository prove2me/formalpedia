-- Prove2me | Theorems.hex_e6.hex_89.Thm_append_linear
-- name    : append_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:41.863821+00:00
-- url     : https://prove2.me/theorems/e689b051-aca3-57db-9558-db4e710b00a6
-- title:
--   append linear: append linear
-- statement:
--   The append linear construction uses the append linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L531-L534
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L531-L534

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem append_linear {d : ℕ} (x1 y1 : Fin (d + 1) → ℝ) (x y : Fin 1 → ℝ)
    : append x1 x + append y1 y = append (x1 + y1) (x + y) := by sorry
