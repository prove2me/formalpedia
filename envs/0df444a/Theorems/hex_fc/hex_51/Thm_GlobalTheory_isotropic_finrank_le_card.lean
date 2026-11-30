-- Prove2me | Theorems.hex_fc.hex_51.Thm_GlobalTheory_isotropic_finrank_le_card
-- name    : GlobalTheory.isotropic_finrank_le_card
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:47.650975+00:00
-- url     : https://prove2.me/theorems/fc51ebe0-5d0d-4cd7-b327-0627ae844715
-- title:
--   Global Theory: isotropic finrank le card
-- statement:
--   The Global Theory construction uses the isotropic finrank le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankIsotropicLeCard.lean#L5-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankIsotropicLeCard.lean#L5-L48

import Mathlib
import Definitions.hex_e6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIsotropicLeCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix

theorem GlobalTheory.isotropic_finrank_le_card (K : Type) [Field K] (κ : Type) [Fintype κ]
    (L : Submodule K ((κ → K) × (κ → K)))
    (hL : ∀ a ∈ L, ∀ b ∈ L, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) :
    Module.finrank K L ≤ Fintype.card κ := by sorry
