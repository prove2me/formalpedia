-- Prove2me | Theorems.hex_dc.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_generatedV_of_generatedMod_6f43397cba69
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_generatedV_of_generatedMod_6f43397cba69
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:22:02.013155+00:00
-- url     : https://prove2.me/theorems/dc2dbaa5-7fff-5ca9-a611-022f07ff2c8b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample generated V of generated Mod 6f43397cba69: P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample g
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample generated V of generated Mod 6f43397cba69 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample generated V of generated Mod 6f43397cba69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/GeneratedVOfGeneratedMod.lean#L57-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/GeneratedVOfGeneratedMod.lean#L57-L121

import Mathlib
import Definitions.hex_55.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsExtra
import Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_ae.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedVOfGeneratedMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenerationOfH1GenAmple
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_generatedV_of_generatedMod_6f43397cba69 {d : K → ℤ} (h : GeneratedMod S ι (KH.quotPart S V) d) :
    KH.GeneratedV S V d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenerationOfH1GenAmple».«generatedV_of_generatedMod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_generatedV_of_generatedMod_6f43397cba69
