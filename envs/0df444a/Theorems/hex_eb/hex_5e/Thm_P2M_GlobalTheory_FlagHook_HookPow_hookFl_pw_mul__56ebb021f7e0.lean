-- Prove2me | Theorems.hex_eb.hex_5e.Thm_P2M_GlobalTheory_FlagHook_HookPow_hookFl_pw_mul__56ebb021f7e0
-- name    : P2M_GlobalTheory_FlagHook_HookPow_hookFl_pw_mul__56ebb021f7e0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:28:05.018781+00:00
-- url     : https://prove2.me/theorems/eb5e758d-bde5-4a35-a2a0-4f0b9636ef97
-- title:
--   P2 M Global Theory Flag Hook Hook Pow hook Fl pw mul  56ebb021f7e0: P2 M Global Theory Flag Hook Hook Pow hook Fl pw mul  56ebb021f7e0
-- statement:
--   The P2 M Global Theory Flag Hook Hook Pow hook Fl pw mul  56ebb021f7e0 construction uses the P2 M Global Theory Flag Hook Hook Pow hook Fl pw mul  56ebb021f7e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSum.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSum.lean#L142-L152

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.HookPow

theorem P2M_GlobalTheory_FlagHook_HookPow_hookFl_pw_mul__56ebb021f7e0 {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (τ : ι) (k : ℕ)
    (G : MvPolynomial (ι × Fin N) ℝ) (h1 : 1 ≤ k) (hk : k ≤ N) :
    hookFl τ k (pw N τ k * G) = degFl ι N G := by sorry

alias «GlobalTheory».«FlagHook».«HookPow».«hookFl_pw_mul'» := P2M_GlobalTheory_FlagHook_HookPow_hookFl_pw_mul__56ebb021f7e0
