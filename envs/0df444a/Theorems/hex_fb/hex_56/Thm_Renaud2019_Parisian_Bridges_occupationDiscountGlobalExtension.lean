-- Prove2me | Theorems.hex_fb.hex_56.Thm_Renaud2019_Parisian_Bridges_occupationDiscountGlobalExtension
-- name    : Renaud2019.Parisian.Bridges.occupationDiscountGlobalExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:45:43.13411+00:00
-- url     : https://prove2.me/theorems/fb566340-1dc0-51dc-b982-16e6c7d6922b
-- title:
--   Continuous extension of occupation discount
-- statement:
--   Extend occupation discount by one before time zero; positive-time variation and the exact derivative come from the occupation integral.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_a5.hex_54.Thm_Renaud2019_Parisian_Bridges_occupationDiscountDerivative
import Theorems.hex_35.hex_4d.Thm_Renaud2019_Parisian_Bridges_occupationDiscountAbsolutelyContinuous
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.occupationDiscountGlobalExtension {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hU : Measurable (fun t => U t ω)) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let B (t : ℝ) :=
      Real.exp (-q*(max 0 t)-p*(Renaud2019.Parisian.negativeOccupation U t.toNNReal ω).toReal)
    B 0 = 1 ∧ (∀ t, 0 ≤ B t ∧ B t ≤ 1) ∧ Continuous B ∧
      LipschitzOnWith ((p+q).toNNReal) B (Ici 0) ∧
      ∀ᵐ t : ℝ, 0 < t →
        HasDerivAt B (-(q+(if U t.toNNReal ω < 0 then p else 0))*B t) t := by sorry
