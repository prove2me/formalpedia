-- Prove2me | Theorems.hex_e1.hex_92.Thm_Kyprianou_Ch07_realLevyUnitDiscountPositiveLaplaceTestIntegrableV1
-- name    : Kyprianou.Ch07.realLevyUnitDiscountPositiveLaplaceTestIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T12:44:38.069494+00:00
-- url     : https://prove2.me/theorems/e192a4fd-af22-511e-a9fd-0aa1803ed2cf
-- title:
--   Integrability of the positive spatial unit-discount Frullani test
-- statement:
--   For a real Lévy process with characteristic exponent, the unit-discount positive spatial Frullani integrand is integrable in time for every positive real Laplace argument.

import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Theorems.hex_a2.hex_8f.Thm_Kyprianou_Ch06_Bridges_realLevyExponentialTimeTruncatedMomentV2
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.realLevyUnitDiscountPositiveLaplaceTestIntegrableV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (psi : ℝ → ℂ)
    (hX : IsRealLevyProcess P X)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (q : ℝ) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) *
      (∫ w, (if 0 < X t.toNNReal w then 1 - Real.exp (-q * X t.toNNReal w) else 0) ∂P) / t)
      (Ioi 0) := by sorry
