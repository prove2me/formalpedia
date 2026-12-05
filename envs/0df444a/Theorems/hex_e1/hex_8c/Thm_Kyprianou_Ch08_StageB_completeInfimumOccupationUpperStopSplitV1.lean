-- Prove2me | Theorems.hex_e1.hex_8c.Thm_Kyprianou_Ch08_StageB_completeInfimumOccupationUpperStopSplitV1
-- name    : Kyprianou.Ch08.StageB.completeInfimumOccupationUpperStopSplitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:25.430584+00:00
-- url     : https://prove2.me/theorems/e18cc934-79cd-5937-b4fb-d01513db39a2
-- title:
--   Reflected upper-stop occupation split on the complete source
-- statement:
--   For a complete probability space, the unrestricted positive-discount reflected occupation splits into the occupation killed at the strict upper exit and the restarted reflected occupation from the barrier, with coefficient given by the discounted passage time.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_66.hex_11.Thm_Kyprianou_Ch08_StageB_sourceInfimumUpperStopGeometryCompleteV1
import Theorems.hex_97.hex_58.Thm_Kyprianou_Ch08_StageB_stoppedInfimumReflectedOccupationSplitV1

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.completeInfimumOccupationUpperStopSplitV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (D : SpectrallyNegativeModel Ω P) (q x a : ℝ)
    (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x < a)
    (Vx Va : Measure ℝ) (hVx : IsResolvent P (reflectAtInf D.X x) q Vx)
    (hVa : IsResolvent P (reflectAtInf D.X a) q Va) :
    Integrable (fun ω => discountedAt q (reflectedInfExit D.X x a ω)) P ∧
    ∃ U : Measure ℝ,
      IsInfimumReflectedPotential P D.X q x a U ∧
      U Set.univ < ⊤ ∧ U (Set.Icc 0 a)ᶜ = 0 ∧
        U + (ENNReal.ofReal (∫ ω, discountedAt q (reflectedInfExit D.X x a ω) ∂P)) • Va = Vx := by sorry
