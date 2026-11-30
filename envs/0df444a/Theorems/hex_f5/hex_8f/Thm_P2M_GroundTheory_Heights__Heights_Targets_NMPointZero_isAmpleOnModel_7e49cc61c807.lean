-- Prove2me | Theorems.hex_f5.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isAmpleOnModel_7e49cc61c807
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isAmpleOnModel_7e49cc61c807
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:50:46.203297+00:00
-- url     : https://prove2.me/theorems/f58f2dab-0bc6-576e-9028-51771d66c305
-- title:
--   P2 M Ground Theory Heights  Heights Targets NMPoint Zero is Ample On Model 7e49cc61c807: P2 M Ground Theory Heights  Heights Targets NMPoint Zero is Ample On Model 7e49cc61c807
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets NMPoint Zero is Ample On Model 7e49cc61c807 construction uses the P2 M Ground Theory Heights  Heights Targets NMPoint Zero is Ample On Model 7e49cc61c807 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/ArithNMInhabitants.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/ArithNMInhabitants.lean#L28-L32

import Mathlib
import Definitions.hex_05.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMSmallSection
import Definitions.hex_1d.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMLift
import Definitions.hex_bc.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StAmpleOnModelRestrict
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_73.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ArithNMInhabitants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NMPointZero

theorem P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isAmpleOnModel_7e49cc61c807 : IsAmpleOnModel (ι := blockIdx fun _ : Unit ↦ 0) unitPoint line.a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NMPointZero».«isAmpleOnModel» := P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isAmpleOnModel_7e49cc61c807
