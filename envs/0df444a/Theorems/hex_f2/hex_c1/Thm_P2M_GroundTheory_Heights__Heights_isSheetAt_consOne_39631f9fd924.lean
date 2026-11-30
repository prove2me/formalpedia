-- Prove2me | Theorems.hex_f2.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_isSheetAt_consOne_39631f9fd924
-- name    : P2M_GroundTheory_Heights__Heights_isSheetAt_consOne_39631f9fd924
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:16.920036+00:00
-- url     : https://prove2.me/theorems/f2c16b58-046f-5552-b5e8-47e571bcd863
-- title:
--   P2 M Ground Theory Heights  Heights is Sheet At cons One 39631f9fd924: P2 M Ground Theory Heights  Heights is Sheet At cons One 39631f9fd924
-- statement:
--   The P2 M Ground Theory Heights  Heights is Sheet At cons One 39631f9fd924 construction uses the P2 M Ground Theory Heights  Heights is Sheet At cons One 39631f9fd924 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L91-L101

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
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
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_isSheetAt_consOne_39631f9fd924 {e : ℕ} (y : Fin e → ℂ) :
    IsSheetAt (affChartIdeal e) (tailProj e) (Fin.cons 1 y) fun y' => (Fin.cons 1 y' : Fin (e + 1) → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«isSheetAt_consOne» := P2M_GroundTheory_Heights__Heights_isSheetAt_consOne_39631f9fd924
