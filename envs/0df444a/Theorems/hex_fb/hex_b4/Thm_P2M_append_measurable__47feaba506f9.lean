-- Prove2me | Theorems.hex_fb.hex_b4.Thm_P2M_append_measurable__47feaba506f9
-- name    : P2M_append_measurable__47feaba506f9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:14.558027+00:00
-- url     : https://prove2.me/theorems/fbb48437-71f7-44bf-ae3e-29d5edf7638d
-- title:
--   P2 M append measurable  47feaba506f9: P2 M append measurable  47feaba506f9
-- statement:
--   The P2 M append measurable  47feaba506f9 construction uses the P2 M append measurable  47feaba506f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L523-L529
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L523-L529

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem P2M_append_measurable__47feaba506f9 {d : ℕ} (t : Fin 1 → ℝ) : Measurable (fun x : Fin d → ℝ ↦ append x t) := by sorry

alias «append_measurable'» := P2M_append_measurable__47feaba506f9
