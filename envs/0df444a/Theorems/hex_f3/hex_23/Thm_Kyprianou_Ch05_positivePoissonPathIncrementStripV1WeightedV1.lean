-- Prove2me | Theorems.hex_f3.hex_23.Thm_Kyprianou_Ch05_positivePoissonPathIncrementStripV1WeightedV1
-- name    : Kyprianou.Ch05.positivePoissonPathIncrementStripV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:24.757994+00:00
-- url     : https://prove2.me/theorems/f323427a-cdbc-4c3d-88d5-4af040d4ffde
-- title:
--   Weighted mark-space extension: positivePoissonPathIncrementStripV1
-- statement:
--   Positive weighted Poisson integral on an arbitrary measurable mark space, generalising positivePoissonPathIncrementStripV1.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, canonical joint jump representation.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positivePoissonPathIncrementStripV1WeightedV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (d : ℝ) :
    let X := fun (t : NNReal) (w : Lambda) =>
      d * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ᵐ w ∂Q, ∀ s t : NNReal, s ≤ t →
      X t w - X s w = d * ((t : ℝ)-(s : ℝ)) +
        (∫⁻ z in Ioc (s : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
          ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal := by sorry
