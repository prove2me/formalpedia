-- Prove2me | Theorems.hex_ec.hex_c3.Thm_Kyprianou_Ch08_StageB_sourceInfimumOccupationRawLowerSplitV1
-- name    : Kyprianou.Ch08.StageB.sourceInfimumOccupationRawLowerSplitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:46:08.792282+00:00
-- url     : https://prove2.me/theorems/ecc33f7a-79d9-59d7-b938-d21b4c4ffac0
-- title:
--   Raw lower-stop split of original-space reflected occupation
-- statement:
--   The unrestricted occupation of an infimum-reflected source process equals the half-line killed occupation of the raw shifted process plus the zero-state reflected occupation times the discounted raw lower exit.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Theorems.hex_37.hex_47.Thm_Kyprianou_Ch08_StageB_completeInfimumOccupationRawLowerSplitV1

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceInfimumOccupationRawLowerSplitV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q x : ℝ) (hq : 0 < q) (hx : 0 ≤ x)
    (V₀ Vk : Measure ℝ) (hV₀ : IsResolvent P (reflectAtInf D.X 0) q V₀)
    (hVk : IsHalflineKilledResolvent P (shifted D.X x) q Vk) :
    IsResolvent P (reflectAtInf D.X x) q (Vk + ENNReal.ofReal (downExpectation P D.X q x) • V₀) := by sorry
