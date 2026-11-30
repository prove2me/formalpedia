-- Prove2me | Theorems.hex_f0.hex_67.Thm_Kyprianou_Ch05_polarTranslatedIntervalPackingV1
-- name    : Kyprianou.Ch05.polarTranslatedIntervalPackingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:47:13.611053+00:00
-- url     : https://prove2.me/theorems/f06733c5-bb52-539c-90a5-7a5a5bebfcca
-- title:
--   Finite measure packing of translates of a symmetric interval
-- statement:
--   Disjoint short intervals centred at integer multiples of a nonzero displacement yield a finite total potential mass bound.
-- source:
--   Bretagnolle (1971), Theorem 3, p.28. https://www.numdam.org/article/SPS_1971__5__21_0.pdf

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.polarTranslatedIntervalPackingV1
    (U : Measure ℝ) [IsFiniteMeasure U] (h : ℝ → ℝ) (c r : ℝ)
    (hr : r ≠ 0) (hc : 0 < c)
    (hbound : ∀ x : ℝ,
      h x * (U (Ioo (-|r|/4) (|r|/4))).toReal ≤
        (U (Ioo (x-|r|/4) (x+|r|/4))).toReal)
    (n : ℕ) (hn : ∀ j : ℕ, j < n → c ≤ h ((j : ℝ)*r)) :
    (n : ℝ)*(c*(U (Ioo (-|r|/4) (|r|/4))).toReal) ≤ (U univ).toReal := by sorry
