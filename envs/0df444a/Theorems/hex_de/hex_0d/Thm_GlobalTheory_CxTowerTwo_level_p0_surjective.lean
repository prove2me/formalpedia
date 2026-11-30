-- Prove2me | Theorems.hex_de.hex_0d.Thm_GlobalTheory_CxTowerTwo_level_p0_surjective
-- name    : GlobalTheory.CxTowerTwo.level_p0_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:41:19.352203+00:00
-- url     : https://prove2.me/theorems/de0d32bc-7a1c-5fde-ba30-a6f73d851d37
-- title:
--   Cx Tower Two: level p0 surjective
-- statement:
--   The Cx Tower Two construction uses the level p0 surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L113-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L113-L120

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C : Type u} [Category.{0} C]

theorem GlobalTheory.CxTowerTwo.level_p0_surjective (K : Cx C) {P P' : ObjectProperty C} (h : P ≤ P') :
    Function.Surjective (lvl K h).p0 := by sorry
