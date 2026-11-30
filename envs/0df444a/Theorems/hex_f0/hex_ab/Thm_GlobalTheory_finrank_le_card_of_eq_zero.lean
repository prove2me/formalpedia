-- Prove2me | Theorems.hex_f0.hex_ab.Thm_GlobalTheory_finrank_le_card_of_eq_zero
-- name    : GlobalTheory.finrank_le_card_of_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:07.676377+00:00
-- url     : https://prove2.me/theorems/f0ab722d-5e9e-4b41-a4d4-1280f5aca75c
-- title:
--   Global Theory: finrank le card of eq zero
-- statement:
--   The Global Theory construction uses the finrank le card of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L281-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L281-L288

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [DecidableEq n]

theorem GlobalTheory.finrank_le_card_of_eq_zero (S : Finset n) (W : Submodule ℂ (n → ℂ))
    (h : ∀ x ∈ W, (∀ k ∈ S, x k = 0) → x = 0) : Module.finrank ℂ W ≤ S.card := by sorry
