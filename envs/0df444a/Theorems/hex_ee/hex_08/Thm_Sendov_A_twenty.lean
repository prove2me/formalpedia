-- Prove2me | Theorems.hex_ee.hex_08.Thm_Sendov_A_twenty
-- name    : Sendov.A_twenty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:00:51.583193+00:00
-- url     : https://prove2.me/theorems/ee08661d-7be7-4e9c-89c5-7e4264ae1fa9
-- title:
--   Sendov: A twenty
-- statement:
--   The Sendov construction uses the A twenty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree20.lean#L36-L39
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree20.lean#L36-L39

import Definitions.hex_1c.hex_11.Def_Sendov_FiniteRange_Reduce
import Definitions.hex_02.hex_d2.Def_Sendov_FiniteRange_Degree20
set_option autoImplicit false
set_option maxRecDepth 8000
open Sendov
open MeasureTheory
variable {α : ℝ}

theorem Sendov.A_twenty (α : ℝ) : A 20 α = 1 - 2 * α / 19 := by sorry
