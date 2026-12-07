-- Prove2me | Theorems.hex_e4.hex_2e.Thm_Kyprianou_Ch10_LampertiRepair_exponential_history_multiplier_gives_compensated_integral
-- name    : Kyprianou.Ch10.LampertiRepair.exponential_history_multiplier_gives_compensated_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:51:26.681421+00:00
-- url     : https://prove2.me/theorems/e42e553f-e000-57bb-b1dc-baf0153c822d
-- title:
--   The exponential history multiplier yields the compensated integral
-- statement:
--   Integrate the exact exponential increment relation against the original earlier event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.exponential_history_multiplier_gives_compensated_integral {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℝ≥0 m) (L : ℝ≥0 → Ω → ℝ) (ψ : ℝ)
    (hNon : ∀ t w, 0 ≤ L t w)
    (hInt : ∀ t, Integrable (L t) P)
    (hJ : Measurable (fun p : ℝ × Ω => L (Real.toNNReal p.1) p.2))
    (hStep : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
      (∫ w in A, L t w ∂P) = Real.exp (((t : ℝ)-(s : ℝ))*ψ) * ∫ w in A, L s w ∂P)
    (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[F s] A) :
    let U (w : Ω) := ∫ r in Ioc (s : ℝ) (t : ℝ), L (Real.toNNReal r) w
    (∀ᵐ w ∂P.restrict A, IntegrableOn (fun r : ℝ => L (Real.toNNReal r) w)
      (Ioc (s : ℝ) (t : ℝ))) ∧ Integrable U (P.restrict A) ∧
      ψ * (∫ w in A, U w ∂P) = (∫ w in A, L t w ∂P) - ∫ w in A, L s w ∂P := by
  sorry
