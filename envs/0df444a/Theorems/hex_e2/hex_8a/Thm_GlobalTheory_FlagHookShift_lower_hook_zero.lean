-- Prove2me | Theorems.hex_e2.hex_8a.Thm_GlobalTheory_FlagHookShift_lower_hook_zero
-- name    : GlobalTheory.FlagHookShift.lower_hook_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:37.446027+00:00
-- url     : https://prove2.me/theorems/e28a1668-dd9f-4eee-a3bf-9fd84ce12bee
-- title:
--   Flag Hook Shift: lower hook zero
-- statement:
--   The Flag Hook Shift construction uses the lower hook zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean#L82-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean#L82-L102

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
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
open GlobalTheory GlobalTheory.FlagHookShift

theorem GlobalTheory.FlagHookShift.lower_hook_zero {N k r : ℕ} (c : Fin N) (h0 : (c : ℕ) ≠ 0) (hr : (c : ℕ) ≠ r) :
    (if hookRho N k r c = 0 then 0
      else shiftE (Function.update (hookRho N k r) c (hookRho N k r c - 1))) = 0 ∨
    ((c : ℕ) + 1 = N ∧ (c : ℕ) < r) := by sorry
