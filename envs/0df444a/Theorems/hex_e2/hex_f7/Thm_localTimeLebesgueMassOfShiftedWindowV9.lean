-- Prove2me | Theorems.hex_e2.hex_f7.Thm_localTimeLebesgueMassOfShiftedWindowV9
-- name    : localTimeLebesgueMassOfShiftedWindowV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:52:47.395584+00:00
-- url     : https://prove2.me/theorems/e2f73597-5d17-5584-924a-3fc11d7eb8fa
-- title:
--   Reference local-time Lebesgue measure assigns each shifted interval its length
-- statement:
--   Lebesgue measure on nonnegative time assigns a right-closed interval beginning at s and of length d precisely mass d.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem localTimeLebesgueMassOfShiftedWindowV9 (s d : NNReal) :
    (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))) (Ioc s (s+d)) = (d : ENNReal) := by sorry
