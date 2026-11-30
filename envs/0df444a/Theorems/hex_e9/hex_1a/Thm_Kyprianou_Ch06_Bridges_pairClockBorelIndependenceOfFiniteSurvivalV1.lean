-- Prove2me | Theorems.hex_e9.hex_1a.Thm_Kyprianou_Ch06_Bridges_pairClockBorelIndependenceOfFiniteSurvivalV1
-- name    : Kyprianou.Ch06.Bridges.pairClockBorelIndependenceOfFiniteSurvivalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:58:32.419937+00:00
-- url     : https://prove2.me/theorems/e91aad40-2ab9-5e04-b68d-565c75f8e6b2
-- title:
--   Borel clock-event independence from finite survival rectangles
-- statement:
--   The finite upper rectangle factorisation extends to the generators which also contain the whole clock space and the empty top tail. Strict positivity makes each whole clock coordinate equivalent almost surely to its zero-threshold tail. Apply the proved Borel rectangle extension to the enlarged generator family.
-- source:
--   Kyprianou (2006), Lemma 6.18, pp.160–161

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Theorems.hex_bb.hex_a4.Thm_Kyprianou_Ch06_pairClockEventIndependenceOfRectanglesV1
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Independence on finite upper rectangles extends to all Borel clock events. -/
theorem Kyprianou.Ch06.Bridges.pairClockBorelIndependenceOfFiniteSurvivalV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f g : Omega → WithTop NNReal) (D : Set Omega)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hD : MeasurableSet D)
    (hpos : ∀ᵐ w ∂P, (0 : WithTop NNReal) < f w ∧ 0 < g w)
    (h : ∀ s t : NNReal,
      P ({w | (s : WithTop NNReal) < f w ∧ (t : WithTop NNReal) < g w} ∩ D) =
        P {w | (s : WithTop NNReal) < f w ∧ (t : WithTop NNReal) < g w} * P D) :
    ∀ U : Set (WithTop NNReal × WithTop NNReal), MeasurableSet U →
      P ({w | (f w, g w) ∈ U} ∩ D) = P {w | (f w, g w) ∈ U} * P D := by
  sorry
