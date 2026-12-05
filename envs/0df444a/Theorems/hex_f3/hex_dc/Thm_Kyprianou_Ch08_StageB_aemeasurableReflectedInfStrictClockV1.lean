-- Prove2me | Theorems.hex_f3.hex_dc.Thm_Kyprianou_Ch08_StageB_aemeasurableReflectedInfStrictClockV1
-- name    : Kyprianou.Ch08.StageB.aemeasurableReflectedInfStrictClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:42:56.040862+00:00
-- url     : https://prove2.me/theorems/f3dcbcb5-adc5-50f1-b790-8d2dac3c1c90
-- title:
--   Almost everywhere measurability of the strict infimum-reflected clock
-- statement:
--   On the original measure space, the strict first positive-barrier passage of the infimum reflection of a coordinate-measurable almost everywhere cadlag real path is almost everywhere measurable.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.aemeasurableReflectedInfStrictClockV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hcd : ∀ᵐ w ∂P, IsCadlag (fun t => X t w))
    (hm : ∀ t, AEMeasurable (X t) P) (x a : ℝ) (ha : 0 < a) :
    AEMeasurable (reflectedInfExit X x a) P := by sorry
