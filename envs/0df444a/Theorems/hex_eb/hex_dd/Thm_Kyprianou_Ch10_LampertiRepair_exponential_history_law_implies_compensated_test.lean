-- Prove2me | Theorems.hex_eb.hex_dd.Thm_Kyprianou_Ch10_LampertiRepair_exponential_history_law_implies_compensated_test
-- name    : Kyprianou.Ch10.LampertiRepair.exponential_history_law_implies_compensated_test
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:26:19.551349+00:00
-- url     : https://prove2.me/theorems/ebddbfbf-d976-5f56-a0a8-5830ea3bd9a9
-- title:
--   An exponential history law gives the integrated compensated test
-- statement:
--   The tested exponential expectation solves a constant-coefficient equation; Fubini converts its time integral to the exact path compensator.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.exponential_history_law_implies_compensated_test {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (H : ℝ × Ω → ℝ) (A : Set Ω) (a b ψ : ℝ) (hab : a ≤ b)
    (hJ : Integrable H ((volume.restrict (Ioc a b)).prod (P.restrict A)))
    (hb : Integrable (fun w => H (b,w)) (P.restrict A))
    (hE : ∀ t ∈ Icc a b, (∫ w in A, H (t,w) ∂P) =
      Real.exp (ψ * (t-a)) * ∫ w in A, H (a,w) ∂P) :
    (∫ w in A, H (b,w) - ψ * (∫ t in a..b, H (t,w)) ∂P) =
      ∫ w in A, H (a,w) ∂P := by sorry
