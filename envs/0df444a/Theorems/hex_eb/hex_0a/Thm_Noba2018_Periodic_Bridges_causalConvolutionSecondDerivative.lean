-- Prove2me | Theorems.hex_eb.hex_0a.Thm_Noba2018_Periodic_Bridges_causalConvolutionSecondDerivative
-- name    : Noba2018.Periodic.Bridges.causalConvolutionSecondDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:58:32.449696+00:00
-- url     : https://prove2.me/theorems/eb0af03c-e26d-5dff-b389-783c2b68efe7
-- title:
--   Second Derivative of Causal Scale Convolution
-- statement:
--   Swap the finite causal convolution and differentiate the smooth shifted density, retaining its boundary term.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_58.hex_81.Thm_Noba2018_Periodic_Bridges_movingConvolutionDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalConvolutionSecondDerivative (C V ρ ρ' : ℝ → ℝ)
    (hV : ContinuousOn V (Ici 0))
    (hρ : ∀ t ≥ 0, HasDerivAt ρ (ρ' t) t)
    (hρ' : ContinuousOn ρ' (Ici 0))
    (hC : ∀ t > 0, HasDerivAt C (∫ u in Ioo (0:ℝ) t, ρ u*V (t-u)) t)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv C)
      (V x*ρ 0 + ∫ z in (0:ℝ)..x, V z*ρ' (x-z)) x := by sorry
