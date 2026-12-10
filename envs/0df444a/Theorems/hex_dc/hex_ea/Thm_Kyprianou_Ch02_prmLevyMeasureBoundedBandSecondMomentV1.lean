-- Prove2me | Theorems.hex_dc.hex_ea.Thm_Kyprianou_Ch02_prmLevyMeasureBoundedBandSecondMomentV1
-- name    : Kyprianou.Ch02.prmLevyMeasureBoundedBandSecondMomentV1
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T11:59:31.232501+00:00
-- url     : https://prove2.me/theorems/dcea5622-fb66-5e35-87f0-8299dbe4efa5
-- title:
--   The bounded-band L2 gate: the second moment of the identity mark on a bounded region
-- statement:
--   Round 45 interface certificate (republished in the platform-required two-stage form). For every BOUNDED measurable region B of the line, the identity mark has a finite second moment with respect to nu.restrict B, with no hypothesis beyond ProbabilityTheory.IsLevyMeasure nu. The reason is that IsLevyMeasure nu says the integral of ENNReal.ofReal (min 1 (x^2)) against nu is finite, and on a bounded region the min is cancelled: min 1 (x^2) equals x^2 there. This is the interface the whole L2 family was missing: the donors prmFiniteRegionMarkedIntegralSquareIntegrableV1, prmFiniteRegionRawMarkedIntegralL2V1, compensatedFiniteRegionL2GivenSecondMomentV1, prmCampbellIdentityImpliesUniformL2V1 and prmSimpleMarkRawIntegralUniformL2LiminfV1 all take MemLp (fun x => x) 2 (nu.restrict B) as a hypothesis, because they are stated for an arbitrary, possibly unbounded, B. The compensated small-jump band region {x | eps <= |x| and |x| < 1} is bounded, so the gate is free there, and the finiteness of nu on that region follows from IsLevyMeasure.measure_setOf_abs_ge_lt_top. The card is published as an open goal and closed by the machine-checked, sorry-free proof file prmLevyMeasureBoundedBandSecondMomentV1.lean, whose body is byte-identical to the local copy local/solGate45.lean.
-- source:
--   Kyprianou (2006), Chapter 10, mission 18389c6b; round 45 interface certificate: the bounded-band L2 gate

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch02.prmLevyMeasureBoundedBandSecondMomentV1
    (ν : Measure ℝ) (hν : ProbabilityTheory.IsLevyMeasure ν)
    {B : Set ℝ} (hBmeas : MeasurableSet B) (hB : ∀ x ∈ B, |x| < 1) :
    MemLp (fun x : ℝ => x) 2 (ν.restrict B) := by sorry
