-- Prove2me | Theorems.hex_e5.hex_56.Thm_Kyprianou_Ch08_StageB_lower_passage_contact_preserved_on_completed_calendar_product
-- name    : Kyprianou.Ch08.StageB.lower_passage_contact_preserved_on_completed_calendar_product
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:16:09.748364+00:00
-- url     : https://prove2.me/theorems/e5563a47-9c6c-5b1a-a4f3-704c01173271
-- title:
--   Lower contact survives calendar extension and reflection
-- statement:
--   At any lower level, adjoining the independent unit exponential calendar coordinate and completing the product does not change the finite strict passage contact probability. It is the upper creeping probability of the reflected version on the completed extension.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_6e.hex_9a.Thm_Kyprianou_Ch08_StageB_lower_passage_contact_eq_reflected_creeping
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch05
open scoped NNReal ENNReal

/-- The strict lower contact is an original-path event: adjoining and
completing the independent calendar coordinate does not change it. -/

theorem Kyprianou.Ch08.StageB.lower_passage_contact_preserved_on_completed_calendar_product {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ) (hp : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω)
    (a : ℝ) :
    let Q := P.prod (expMeasure 1)
    let C := NullMeasurableSpace (Ω × ℝ) Q
    (P {ω | postPassageValue X (tauMinus X (-a) ω) ω = some (-a)}).toReal =
      creepingProbability Q.completion (fun t (z : C) => -Y t z.1)
        (fun _ => (⊤ : WithTop ℝ≥0)) a := by sorry
