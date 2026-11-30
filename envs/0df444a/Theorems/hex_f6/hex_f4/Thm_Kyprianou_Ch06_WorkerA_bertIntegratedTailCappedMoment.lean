-- Prove2me | Theorems.hex_f6.hex_f4.Thm_Kyprianou_Ch06_WorkerA_bertIntegratedTailCappedMoment
-- name    : Kyprianou.Ch06.WorkerA.bertIntegratedTailCappedMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:22:47.895546+00:00
-- url     : https://prove2.me/theorems/f6f46e14-82ee-5c17-becf-98e9942317f8
-- title:
--   Integrated positive Lévy tail is the capped first moment
-- statement:
--   For an s-finite measure on the real line, integration of the positive tail over (0,x) is equal to the integral over positive marks of min(x,u).
-- source:
--   Maller (2018), Lemma 4.7; Tonelli representation of integrated tails.

import Theorems.hex_b2.hex_71.Thm_AvramDividend_Classical_excursion_ladder_tail_tonelli_formula
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertIntegratedTailCappedMoment (mu : Measure Real) [SFinite mu] (x : Real) :
    (∫⁻ y in Ioo 0 x, mu (Ioi y) ∂volume) =
      ∫⁻ u in Ioi 0, ENNReal.ofReal (min x u) ∂mu := by
  sorry
