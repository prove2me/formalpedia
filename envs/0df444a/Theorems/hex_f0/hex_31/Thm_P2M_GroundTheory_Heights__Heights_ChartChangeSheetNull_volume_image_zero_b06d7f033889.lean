-- Prove2me | Theorems.hex_f0.hex_31.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_volume_image_zero_b06d7f033889
-- name    : P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_volume_image_zero_b06d7f033889
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:16:03.384775+00:00
-- url     : https://prove2.me/theorems/f031f5f2-a3b8-5e6b-beb2-25c7a5e92a02
-- title:
--   P2 M Ground Theory Heights  Heights Chart Change Sheet Null volume image zero b06d7f033889: P2 M Ground Theory Heights  Heights Chart Change Sheet Null volume image zero b06d7f033889
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Change Sheet Null volume image zero b06d7f033889 construction uses the P2 M Ground Theory Heights  Heights Chart Change Sheet Null volume image zero b06d7f033889 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L55-L61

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

theorem P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_volume_image_zero_b06d7f033889 {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {u : Fin n → ℂ} (hJ : J.IsPrime) (hA : IsFiniteProjection J A) (hu : linForm u ∉ J) :
    volume ((fun x => A *ᵥ x) '' {x | x ∈ zeroSet J ∧ linEval u x = 0}) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartChangeSheetNull».«volume_image_zero» := P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_volume_image_zero_b06d7f033889
