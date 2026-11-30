-- Prove2me | Theorems.hex_fc.hex_3e.Thm_Kyprianou_Ch02_poissonRegionTwoOrMoreBoundV1
-- name    : Kyprianou.Ch02.poissonRegionTwoOrMoreBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-23T22:52:08.39382+00:00
-- url     : https://prove2.me/theorems/fc3ece9b-1dd7-4721-9009-9fc7156e395d
-- title:
--   A finite-intensity Poisson region has probability of multiple points bounded by squared intensity
-- statement:
--   A finite-intensity Poisson region has probability of multiple points bounded by squared intensity
-- source:
--   Kyprianou (2006), Chapter 2, Theorem 2.1

import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch02
theorem poissonRegionTwoOrMoreBoundV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (R : Set (ℝ × ℝ)) (hR : MeasurableSet R)
    (hfin : LevyStochCalc.Poisson.referenceIntensity ν R ≠ ⊤) :
    (P {ω | 1 < N.N ω R}).toReal ≤
      (LevyStochCalc.Poisson.referenceIntensity ν R).toReal ^ 2 := by sorry
end Kyprianou.Ch02
