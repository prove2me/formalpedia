-- Prove2me | Theorems.hex_ee.hex_1e.Thm_Kyprianou_Ch08_StageB_source_gou_ambient_complete
-- name    : Kyprianou.Ch08.StageB.source_gou_ambient_complete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:35:10.887935+00:00
-- url     : https://prove2.me/theorems/ee1e3d85-b6ff-5fd8-9ff2-7d4e6d3bc710
-- title:
--   An actual completed-natural GOU input has a complete ambient probability law
-- statement:
--   If a generalized Ornstein–Uhlenbeck input on P already has its stipulated completed-natural filtration, then the ambient measure P is complete.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.NullMeasurable

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_gou_ambient_complete {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : GOUInput Ω P) : P.IsComplete := by sorry
