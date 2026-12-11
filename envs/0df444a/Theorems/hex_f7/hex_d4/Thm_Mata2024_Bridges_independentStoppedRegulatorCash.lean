-- Prove2me | Theorems.hex_f7.hex_d4.Thm_Mata2024_Bridges_independentStoppedRegulatorCash
-- name    : Mata2024.Bridges.independentStoppedRegulatorCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:05:54.72353+00:00
-- url     : https://prove2.me/theorems/f7d4559c-5c52-5ee3-a6a3-9b8364d90b48
-- title:
--   Discount addition for independent exponential stopped regulator cash
-- statement:
--   Discount addition for independent exponential stopped regulator cash. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.independentStoppedRegulatorCash {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → U) (T : Ω → ℝ≥0)
    (hX : Measurable X) (hT : Measurable T) (hI : IndepFun T X P)
    (q r : ℝ) (hq : 0 < q)
    (hTail : ∀ t : ℝ≥0, P {ω | t < T ω} = ENNReal.ofReal (Real.exp (-r*(t:ℝ))))
    (A : ℝ≥0 → Ω → ℝ) (g : ℝ≥0×U → ℝ) (hg : Measurable g)
    (hA : ∀ᵐ ω ∂P, (∀ t, A t ω = g (t,X ω)) ∧ Monotone (fun t => A t ω) ∧
        0 ≤ A 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) :
    stoppedNPV P q A T = ∫⁻ ω, discountedIntegral (q+r) (fun t => A t ω) ∂P := by sorry
