-- Prove2me | Theorems.hex_e2.hex_54.Thm_GlobalTheory_AdelicSvN_fromBlocks_mulVec_inr
-- name    : GlobalTheory.AdelicSvN.fromBlocks_mulVec_inr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:47:15.757044+00:00
-- url     : https://prove2.me/theorems/e254103b-38e4-5df4-b42e-212386f636b9
-- title:
--   Adelic Sv N: from Blocks mul Vec inr
-- statement:
--   The Adelic Sv N construction uses the from Blocks mul Vec inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesForm.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesForm.lean#L16-L19

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.AdelicSvN

theorem GlobalTheory.AdelicSvN.fromBlocks_mulVec_inr {F : Type} [Field F] {κ : Type} [Fintype κ]
    (A B C D : Matrix κ κ F) (v : κ ⊕ κ → F) :
    (Matrix.fromBlocks A B C D *ᵥ v) ∘ Sum.inr = C *ᵥ (v ∘ Sum.inl) + D *ᵥ (v ∘ Sum.inr) := by sorry
