-- Prove2me | Theorems.hex_ee.hex_63.Thm_ActuarialValuation_svInsurancePV_zero_interest
-- name    : ActuarialValuation.svInsurancePV_zero_interest
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:26:11.411972+00:00
-- url     : https://prove2.me/theorems/ee63fa07-4ebf-464c-b93a-ffd66221d19f
-- title:
--   Exponential Gompertz Makeham hazards and insurance valuation: svInsurancePV_zero_interest
-- statement:
--   Under a probability measure, a unit benefit with zero force of interest has expected discounted present value exactly one.
--
--   Mathematical relation:
--
--   $$
--   svInsurancePV\_zero\_interest
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 14, 8 and Appendix A, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.actuaries.org.uk/system/files/field/document/Technical%20Workshop%20October%202019%20Slide%20Deck.pdf. Published source page 211 of Promislow's 2015 edition provides the thematic mathematical context. The target Lean identity is an original derivation, not a verbatim published result.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_d7.hex_bc.Def_actuarial_svInsurancePresentValue

namespace ActuarialValuation

theorem svInsurancePV_zero_interest (Ω : Type*) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (T : Ω → ℝ) [MeasureTheory.IsProbabilityMeasure μ] (T : Ω → ℝ) : svInsurancePresentValue μ T 0 = 1 := by sorry

end ActuarialValuation
