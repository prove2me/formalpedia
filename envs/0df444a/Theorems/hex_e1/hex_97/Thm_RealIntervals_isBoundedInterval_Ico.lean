-- Prove2me | Theorems.hex_e1.hex_97.Thm_RealIntervals_isBoundedInterval_Ico
-- name    : RealIntervals.isBoundedInterval_Ico
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:35:37.266625+00:00
-- url     : https://prove2.me/theorems/e197fe8f-4118-4879-bf20-912e9b70010a
-- title:
--   Real Intervals: is Bounded Interval Ico
-- statement:
--   The Real Intervals construction uses the is Bounded Interval Ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L205-L206
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L205-L206

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.isBoundedInterval_Ico (a b : ℝ) (lt : a < b) : isBoundedInterval (Ico a b) := by sorry
