-- Prove2me | Theorems.hex_e5.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionTailMass_tendsto_tail_559dd0b79de6
-- name    : P2M_GroundTheory_Heights__Heights_SliceSectionTailMass_tendsto_tail_559dd0b79de6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:40.04473+00:00
-- url     : https://prove2.me/theorems/e58e4ffa-a8fb-5bd6-b0af-51097b0e4371
-- title:
--   P2 M Ground Theory Heights  Heights Slice Section Tail Mass tendsto tail 559dd0b79de6: P2 M Ground Theory Heights  Heights Slice Section Tail Mass tendsto tail 559dd0b79de6
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Section Tail Mass tendsto tail 559dd0b79de6 construction uses the P2 M Ground Theory Heights  Heights Slice Section Tail Mass tendsto tail 559dd0b79de6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceSectionTailMass.lean#L18-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceSectionTailMass.lean#L18-L66

import Mathlib
import Definitions.hex_db.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceSectionTailMass
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_3f.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceComponents
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_fd.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionTailMass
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
open scoped ContDiff
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_SliceSectionTailMass_tendsto_tail_559dd0b79de6 {n d : ℕ} (h : HermNorm n) (I : Ideal (MvPolynomial (Fin n) ℂ))
    (ℓ : Fin n → ℂ) (hMF : SliceMassFinite.Statement) (hprime : I.IsPrime) (hmem : linForm ℓ - 1 ∈ I)
    (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) = (d : ℕ)) :
    Tendsto (fun k =>  varInt I d (fun x => 1 - sliceCut h k x)
      (fun _ x => Real.log (h.dualNorm x))) atTop (𝓝 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceSectionTailMass».«tendsto_tail» := P2M_GroundTheory_Heights__Heights_SliceSectionTailMass_tendsto_tail_559dd0b79de6
