-- Prove2me | Theorems.hex_e5.hex_fc.Thm_Renaud2019_Parisian_Bridges_initialDividendExpectationBudget
-- name    : Renaud2019.Parisian.Bridges.initialDividendExpectationBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:56:23.358461+00:00
-- url     : https://prove2.me/theorems/e5fcaa95-8004-5170-adba-268ea01c9e35
-- title:
--   Add the funded initial atom to the cash budget
-- statement:
--   Integrate the initial funded-gradient bound with the later expected cash inequality.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_92.hex_13.Thm_Renaud2019_Parisian_Bridges_initialDividendFundedGradient
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.initialDividendExpectationBudget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℝ → ℝ) (x R α : ℝ) (hf : Differentiable ℝ f)
    (hx : x ≤ R) (hGrad : ∀ y ∈ Icc (0:ℝ) R, α ≤ deriv f y)
    (hB : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (d V : Ω → ℝ)
    (hd : Integrable d P) (hV : Integrable V P)
    (hFund : ∀ ω, 0 ≤ d ω ∧ d ω ≤ max 0 x)
    (hcash : (∫ ω,α*V ω ∂P) ≤ ∫ ω,f (x-d ω) ∂P) :
    α*(∫ ω, V ω+d ω ∂P) ≤ f x := by sorry
