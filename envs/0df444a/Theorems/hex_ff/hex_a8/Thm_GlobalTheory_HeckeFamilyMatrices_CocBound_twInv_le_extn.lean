-- Prove2me | Theorems.hex_ff.hex_a8.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_twInv_le_extn
-- name    : GlobalTheory.HeckeFamilyMatrices.CocBound.twInv_le_extn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:15:46.804747+00:00
-- url     : https://prove2.me/theorems/ffa8beca-8b4e-5c29-a5b0-47b6dae41869
-- title:
--   Coc Bound: tw Inv le extn
-- statement:
--   The Coc Bound construction uses the tw Inv le extn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankCocyclesAddTwistedInvariantLeExtension.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankCocyclesAddTwistedInvariantLeExtension.lean#L75-L81

import Mathlib
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CocBound
variable {G : Type} [Group G] {E : Type} [AddCommGroup E] [Module ℂ E]

theorem GlobalTheory.HeckeFamilyMatrices.CocBound.twInv_le_extn (Γ : Subgroup G) (ρ : G → E →ₗ[ℂ] E) (s : G) :
    twInv Γ s (ρ s) ≤ extn Γ ρ s := by sorry
