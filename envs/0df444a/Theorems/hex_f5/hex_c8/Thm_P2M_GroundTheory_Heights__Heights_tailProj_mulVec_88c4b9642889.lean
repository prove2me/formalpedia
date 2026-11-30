-- Prove2me | Theorems.hex_f5.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_tailProj_mulVec_88c4b9642889
-- name    : P2M_GroundTheory_Heights__Heights_tailProj_mulVec_88c4b9642889
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:20:10.574468+00:00
-- url     : https://prove2.me/theorems/f5c8fb09-62c1-593d-bf08-f30a038d2bce
-- title:
--   P2 M Ground Theory Heights  Heights tail Proj mul Vec 88c4b9642889: P2 M Ground Theory Heights  Heights tail Proj mul Vec 88c4b9642889
-- statement:
--   The P2 M Ground Theory Heights  Heights tail Proj mul Vec 88c4b9642889 construction uses the P2 M Ground Theory Heights  Heights tail Proj mul Vec 88c4b9642889 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L18-L20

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

theorem P2M_GroundTheory_Heights__Heights_tailProj_mulVec_88c4b9642889 (e : ℕ) (x : Fin (e + 1) → ℂ) : tailProj e *ᵥ x = Fin.tail x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«tailProj_mulVec» := P2M_GroundTheory_Heights__Heights_tailProj_mulVec_88c4b9642889
