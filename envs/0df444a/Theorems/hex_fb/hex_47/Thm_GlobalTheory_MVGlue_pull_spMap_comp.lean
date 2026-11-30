-- Prove2me | Theorems.hex_fb.hex_47.Thm_GlobalTheory_MVGlue_pull_spMap_comp
-- name    : GlobalTheory.MVGlue.pull_spMap_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T01:30:47.169803+00:00
-- url     : https://prove2.me/theorems/fb47d39d-0f80-5ca1-a3fa-96b80053ebb1
-- title:
--   MVGlue: pull sp Map comp
-- statement:
--   The MVGlue construction uses the pull sp Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisExtendClassCoprimeEtaleExcision.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisExtendClassCoprimeEtaleExcision.lean#L28-L31

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_35.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationPullbackInjective
import Definitions.hex_c8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayCongrModOfIsCoprimeStatement
import Definitions.hex_0c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapSpanSingletonDivisibilityDescendsStatement
import Definitions.hex_5c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MayerVietorisExtendClassCoprimeEtaleExcision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.MVGlue

theorem GlobalTheory.MVGlue.pull_spMap_comp (q : ℕ) {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (n i : ℤ) (x : Ht q (sp A) n i) :
    pull _ (spMap (g.comp f)) _ _ x = pull _ (spMap g) _ _ (pull _ (spMap f) _ _ x) := by sorry
