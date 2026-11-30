-- Prove2me | Theorems.hex_ea.hex_73.Thm_GlobalTheory_AlmostEt_exists_surj_hom_zmod_of_isPGroup
-- name    : GlobalTheory.AlmostEt.exists_surj_hom_zmod_of_isPGroup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:12:32.5643+00:00
-- url     : https://prove2.me/theorems/ea730418-46cb-5eca-8e6c-c2919e2c4943
-- title:
--   Almost Et: exists surj hom zmod of is PGroup
-- statement:
--   The Almost Et construction uses the exists surj hom zmod of is PGroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSurjHomZmodOfIsPGroup.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSurjHomZmodOfIsPGroup.lean#L8-L25

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_4d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSurjHomZmodOfIsPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.exists_surj_hom_zmod_of_isPGroup :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] [Nontrivial G],
      IsPGroup p G → ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ := by sorry
