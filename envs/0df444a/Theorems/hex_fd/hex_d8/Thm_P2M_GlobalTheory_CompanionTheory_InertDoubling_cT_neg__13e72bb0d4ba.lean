-- Prove2me | Theorems.hex_fd.hex_d8.Thm_P2M_GlobalTheory_CompanionTheory_InertDoubling_cT_neg__13e72bb0d4ba
-- name    : P2M_GlobalTheory_CompanionTheory_InertDoubling_cT_neg__13e72bb0d4ba
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:04:01.048514+00:00
-- url     : https://prove2.me/theorems/fdd8b9f5-de99-495d-90f4-c804a26aaa77
-- title:
--   P2 M Global Theory Companion Theory Inert Doubling c T neg  13e72bb0d4ba: P2 M Global Theory Companion Theory Inert Doubling c T neg  13e72bb0d4ba
-- statement:
--   The P2 M Global Theory Companion Theory Inert Doubling c T neg  13e72bb0d4ba construction uses the P2 M Global Theory Companion Theory Inert Doubling c T neg  13e72bb0d4ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/CompletionExists.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/CompletionExists.lean#L47-L48

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_72.hex_62.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CompletionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.InertZeta GlobalTheory.Doubling GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertDoubling
variable {L : Type} [Field L] {σ : L →+* L} {m p : Type}

theorem P2M_GlobalTheory_CompanionTheory_InertDoubling_cT_neg__13e72bb0d4ba (M : Matrix m p L) : cT σ (-M) = -cT σ M := by sorry

alias «GlobalTheory».«CompanionTheory».«InertDoubling».«cT_neg'» := P2M_GlobalTheory_CompanionTheory_InertDoubling_cT_neg__13e72bb0d4ba
