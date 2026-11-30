-- Prove2me | Theorems.hex_ea.hex_cd.Thm_Kyprianou_Ch02_exercise27ContinuousPathsOnlyIfV1
-- name    : Kyprianou.Ch02.exercise27ContinuousPathsOnlyIfV1
-- status  : Open
-- author  : @WillR
-- created : 2026-11-23T23:38:29.730911+00:00
-- url     : https://prove2.me/theorems/eacded3c-7118-4be3-a2fe-8661e11cdcd8
-- title:
--   Continuous Levy paths imply zero Levy measure
-- statement:
--   Continuous Levy paths imply zero Levy measure. Derived from the strict jump-tail probability and countably many reciprocal thresholds.
-- source:
--   Kyprianou (2006), Chapter 2, Exercise 2.7, exact projection of parent 38e63dd3-adcd-4a67-9720-963452efddea

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch02.exercise27ContinuousPathsOnlyIfV1
    (a : ℝ) (σ : ℝ≥0) (ν : Measure ℝ)
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨-a, σ ^ 2, ν, hν⟩ ξ))
    :
    (∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => X t ω)) → ν = 0 := by sorry
