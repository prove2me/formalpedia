-- Prove2me | Theorems.hex_ed.hex_44.Thm_P2M_GroundTheory_Heights__Heights_SegreChartAbsIntegrable_proof_3e86c8cb45b9
-- name    : P2M_GroundTheory_Heights__Heights_SegreChartAbsIntegrable_proof_3e86c8cb45b9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:42.363433+00:00
-- url     : https://prove2.me/theorems/ed440bee-7a85-5764-8047-0242e727aed6
-- title:
--   P2 M Ground Theory Heights  Heights Segre Chart Abs Integrable proof 3e86c8cb45b9: P2 M Ground Theory Heights  Heights Segre Chart Abs Integrable proof 3e86c8cb45b9
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Chart Abs Integrable proof 3e86c8cb45b9 construction uses the P2 M Ground Theory Heights  Heights Segre Chart Abs Integrable proof 3e86c8cb45b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreChartAbsIntegrable.lean#L20-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreChartAbsIntegrable.lean#L20-L49

import Mathlib
import Definitions.hex_74.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartAbsIntegrable
import Definitions.hex_3c.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartSheetCompare
import Definitions.hex_2e.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsPosDensMeasurable
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_4c.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartAbsIntegrable
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_64.hex_64.Thm_P2M_GroundTheory_Heights__Heights_CutOffGradient_proof_81aaa98bdfc1
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
import Theorems.hex_c5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_bb.hex_85.Thm_P2M_GroundTheory_Heights__Heights_VarIntAdd_proof_5f0bc402ccc8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm)
open ComplexSets Matrix

theorem P2M_GroundTheory_Heights__Heights_SegreChartAbsIntegrable_proof_3e86c8cb45b9 (h₁ : SliceMassFinite.Statement)
    (h₂ : SegreChartSheetCompare.Statement) : SegreChartAbsIntegrable.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreChartAbsIntegrable».«proof» := P2M_GroundTheory_Heights__Heights_SegreChartAbsIntegrable_proof_3e86c8cb45b9
