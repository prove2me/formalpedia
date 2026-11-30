-- Prove2me | Theorems.hex_e0.hex_50.Thm_GlobalTheory_BadCount_untwist_apply
-- name    : GlobalTheory.BadCount.untwist_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:28:07.023231+00:00
-- url     : https://prove2.me/theorems/e050c7f1-704c-5f5a-a417-f837c24f2977
-- title:
--   Bad Count: untwist apply
-- statement:
--   The Bad Count construction uses the untwist apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbRegCountOfRanks.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbRegCountOfRanks.lean#L21-L22

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_b4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbRegOfIsBaseChange
import Definitions.hex_ad.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeCardMulFinrankCharacterSpaceBaseChangeStatement
import Definitions.hex_15.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbedsInRegularRepresentationCopiesOfGroupDetermStatement
import Definitions.hex_d5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbedsInRegularRepresentationCopiesOfCharacterTwStatement
import Definitions.hex_6b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbRegCountOfRanks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
open GlobalTheory GlobalTheory.BadCount

theorem GlobalTheory.BadCount.untwist_apply {Γ W : Type} [Group Γ] [AddCommGroup W] [Module ℂ W] (ρ' : Representation ℂ Γ W)
    (χ : Γ →* ℂˣ) (g : Γ) (w : W) : untwist ρ' χ g w = (((χ g)⁻¹ : ℂˣ) : ℂ) • ρ' g w := by sorry
