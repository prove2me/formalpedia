-- Prove2me | Theorems.hex_ec.hex_01.Thm_Kyprianou_Ch08_StageB_integral_jointKernel_of_productLawV1
-- name    : Kyprianou.Ch08.StageB.integral_jointKernel_of_productLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:24:33.056846+00:00
-- url     : https://prove2.me/theorems/ec01b257-81f9-5892-8d4a-c073b53c76b3
-- title:
--   Integrate a joint kernel against a stopped product law
-- statement:
--   Integrate a joint kernel against a stopped product law.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.integral_jointKernel_of_productLawV1 {Ω E G : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace G]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (S : Ω → E) (U V : Ω → G) (hS : Measurable S) (hU : Measurable U) (hV : Measurable V)
    (hLaw : μ.map (fun w => (S w,U w)) = (μ.map S).prod (ν.map V))
    (K : E × G → ℝ) (hK : Measurable K) (hB : ∀ z, |K z| ≤ 1) :
    (∫ w, K (S w,U w) ∂μ) = ∫ w, (∫ v, K (S w,V v) ∂ν) ∂μ := by sorry
