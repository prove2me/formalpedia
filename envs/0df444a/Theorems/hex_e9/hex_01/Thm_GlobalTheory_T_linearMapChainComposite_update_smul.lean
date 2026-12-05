-- Prove2me | Theorems.hex_e9.hex_01.Thm_GlobalTheory_T_linearMapChainComposite_update_smul
-- name    : GlobalTheory.T.linearMapChainComposite_update_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:38:04.363147+00:00
-- url     : https://prove2.me/theorems/e901b673-6bc5-59a0-8f71-04b01b2463b6
-- title:
--   T: linear Map Chain Composite update smul
-- statement:
--   The T construction uses the linear Map Chain Composite update smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LinearMapChainCompositeUpdateSmulStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LinearMapChainCompositeUpdateSmulStatement.lean#L7-L10

import Mathlib
import Definitions.hex_4a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearMapChainCompositeUpdateSmul
import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_3e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearMapChainCompositeUpdateSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FunObj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linearMapChainComposite_update_smul : ∀ {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (k : ∀ j, V j →ₗ[ℂ] V (j + 1)) (j₀ : ℕ)
    (c : ℂ) (A : V j₀ →ₗ[ℂ] V (j₀ + 1)) (n : ℕ), j₀ < n →
    chainTo (Function.update k j₀ (c • A)) n = c • chainTo (Function.update k j₀ A) n := by sorry
