-- Prove2me | Theorems.hex_fe.hex_b0.Thm_Sendov_B44_45_A_hi
-- name    : Sendov.B44_45.A_hi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:19:58.189118+00:00
-- url     : https://prove2.me/theorems/feb04376-6a9c-5a4a-b9cc-dde381f7f694
-- title:
--   B44 45: A hi
-- statement:
--   The B44 45 construction uses the A hi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree44_45.lean#L36-L36
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree44_45.lean#L36-L36

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_35.hex_67.Def_Sendov_FiniteRange_Degree44_45
set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B44_45

theorem Sendov.B44_45.A_hi (α : ℝ) : A 45 α = 1 - 2 * α / 44 := by sorry
