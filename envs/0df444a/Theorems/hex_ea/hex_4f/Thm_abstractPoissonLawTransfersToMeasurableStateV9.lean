-- Prove2me | Theorems.hex_ea.hex_4f.Thm_abstractPoissonLawTransfersToMeasurableStateV9
-- name    : abstractPoissonLawTransfersToMeasurableStateV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:05:01.165694+00:00
-- url     : https://prove2.me/theorems/ea4fad1f-ae56-52ed-9e6b-6f7bfdc62462
-- title:
--   Poisson finite counts transfer to measurable state
-- statement:
--   Pushing forward the sample space preserves the abstract Poisson count laws for a measurable observed restriction.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem abstractPoissonLawTransfersToMeasurableStateV9
    {Ω W E : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E)
    (state : Ω → W) (hs : Measurable state)
    (N : W → Measure E) (hN : Measurable N)
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02 P m (N ∘ state))
    (Q : Measure W) [IsProbabilityMeasure Q] (hQ : Q = Measure.map state P) :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02 Q m N := by sorry
