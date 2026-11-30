-- Prove2me | Theorems.hex_ef.hex_34.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_continuous_linEval_13845884ca6a
-- name    : P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_continuous_linEval_13845884ca6a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:20:20.012985+00:00
-- url     : https://prove2.me/theorems/ef34bd2f-271d-5399-b822-f8a0de1dbe92
-- title:
--   P2 M Ground Theory Heights  Heights Chart Change Sheet Null continuous lin Eval 13845884ca6a: P2 M Ground Theory Heights  Heights Chart Change Sheet Null continuous lin Eval 13845884ca6a
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Change Sheet Null continuous lin Eval 13845884ca6a construction uses the P2 M Ground Theory Heights  Heights Chart Change Sheet Null continuous lin Eval 13845884ca6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L21-L23

import Mathlib
import Definitions.hex_4d.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeSheetNull
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_dc.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeSheetNull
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
noncomputable section
open GroundTheory.Heights₂.Heights.ChartChangeSheetNull
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_continuous_linEval_13845884ca6a (u : Fin n → ℂ) : Continuous (linEval u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartChangeSheetNull».«continuous_linEval» := P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_continuous_linEval_13845884ca6a
