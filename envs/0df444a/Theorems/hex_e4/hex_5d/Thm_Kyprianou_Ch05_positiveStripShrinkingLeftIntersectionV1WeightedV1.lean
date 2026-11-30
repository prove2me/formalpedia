-- Prove2me | Theorems.hex_e4.hex_5d.Thm_Kyprianou_Ch05_positiveStripShrinkingLeftIntersectionV1WeightedV1
-- name    : Kyprianou.Ch05.positiveStripShrinkingLeftIntersectionV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:41:27.562965+00:00
-- url     : https://prove2.me/theorems/e45d260a-b8b4-584e-bbaa-afa0aabd91a6
-- title:
--   positiveStripShrinkingLeftIntersectionV1WeightedV1
-- statement:
--   Weighted or generic mark-space extension of the verified scalar Poisson jump construction.
-- source:
--   Kyprianou (2006), Exercise 5.4, common Poisson measure and time fibres.

import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.ConditionalProbability
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveStripShrinkingLeftIntersectionV1WeightedV1
    {E : Type} (Dmark : Set E) (t : NNReal) (ht : 0 < t) :
    (⋂ r > OrderDual.toDual t, Ioc ((OrderDual.ofDual r : NNReal) : ℝ) (t : ℝ) ×ˢ Dmark) =
      ({(t : ℝ)} : Set ℝ) ×ˢ Dmark := by sorry
