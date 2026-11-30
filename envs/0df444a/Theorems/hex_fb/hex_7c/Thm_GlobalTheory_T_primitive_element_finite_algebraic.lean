-- Prove2me | Theorems.hex_fb.hex_7c.Thm_GlobalTheory_T_primitive_element_finite_algebraic
-- name    : GlobalTheory.T.primitive_element_finite_algebraic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:26.561431+00:00
-- url     : https://prove2.me/theorems/fb7cac52-c9df-59f0-9eb7-78ff16061345
-- title:
--   T: primitive element finite algebraic
-- statement:
--   The T construction uses the primitive element finite algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementFiniteAlgebraicStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementFiniteAlgebraicStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementFiniteAlgebraic
import Mathlib
import Definitions.hex_96.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementFiniteAlgebraicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.primitive_element_finite_algebraic : ∀ (K C : Type) [Field K] [CharZero K] [Field C] [Algebra K C] (m : ℕ) (a : Fin m → C), (∀ j, IsAlgebraic K (a j)) → ∃ α : C, IsAlgebraic K α ∧ ∀ j, a j ∈ IntermediateField.adjoin K {α} := by sorry
