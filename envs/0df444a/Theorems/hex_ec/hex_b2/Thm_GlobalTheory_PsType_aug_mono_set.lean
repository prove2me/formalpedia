-- Prove2me | Theorems.hex_ec.hex_b2.Thm_GlobalTheory_PsType_aug_mono_set
-- name    : GlobalTheory.PsType.aug_mono_set
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:23:25.918074+00:00
-- url     : https://prove2.me/theorems/ecb2f5db-6ebe-5fd7-9ee0-ac580dad6d95
-- title:
--   Ps Type: aug mono set
-- statement:
--   The Ps Type construction uses the aug mono set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigenvectorEqZeroOfMemTwistedSpanChain.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigenvectorEqZeroOfMemTwistedSpanChain.lean#L25-L30

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_af.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterEigenspaceIsComplPrincipalSeriesTwistedStatement
import Definitions.hex_9c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigEqZeroOfMemAugOfNotIntertwineStatement
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigTranslateOfSubMemAugStatement
import Definitions.hex_ca.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenvectorEqZeroOfMemTwistedSpanChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.aug_mono_set {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    {A B : Set G} (θ : G → ℂ) (h : A ⊆ B) : aug π A θ ≤ aug π B θ := by sorry
