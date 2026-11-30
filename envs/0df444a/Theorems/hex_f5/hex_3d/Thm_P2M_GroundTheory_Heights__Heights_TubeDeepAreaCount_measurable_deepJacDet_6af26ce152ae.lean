-- Prove2me | Theorems.hex_f5.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepJacDet_6af26ce152ae
-- name    : P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepJacDet_6af26ce152ae
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:17.948973+00:00
-- url     : https://prove2.me/theorems/f53d8b79-6eaa-583b-b35b-9afedc32e724
-- title:
--   P2 M Ground Theory Heights  Heights Tube Deep Area Count measurable deep Jac Det 6af26ce152ae: P2 M Ground Theory Heights  Heights Tube Deep Area Count measurable deep Jac Det 6af26ce152ae
-- statement:
--   The P2 M Ground Theory Heights  Heights Tube Deep Area Count measurable deep Jac Det 6af26ce152ae construction uses the P2 M Ground Theory Heights  Heights Tube Deep Area Count measurable deep Jac Det 6af26ce152ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean#L49-L51

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_de.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCount
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_68.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.TubeDeepAreaCount
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepJacDet_6af26ce152ae (P : MvPolynomial (Fin (d + 1)) ℂ) (s : (Fin (d + 1) → ℂ) → Fin n → ℂ)
    (I : Fin d → Fin n) : Measurable (deepJacDet P s I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TubeDeepAreaCount».«measurable_deepJacDet» := P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepJacDet_6af26ce152ae
