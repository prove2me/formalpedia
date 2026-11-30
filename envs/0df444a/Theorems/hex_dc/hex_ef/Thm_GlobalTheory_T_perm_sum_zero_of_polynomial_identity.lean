-- Prove2me | Theorems.hex_dc.hex_ef.Thm_GlobalTheory_T_perm_sum_zero_of_polynomial_identity
-- name    : GlobalTheory.T.perm_sum_zero_of_polynomial_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:33:10.267996+00:00
-- url     : https://prove2.me/theorems/dcef9558-b1d4-4ebe-95e2-c57b8d3ed482
-- title:
--   T: perm sum zero of polynomial identity
-- statement:
--   The T construction uses the perm sum zero of polynomial identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PermSumZeroOfPolynomialIdentityStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PermSumZeroOfPolynomialIdentityStatement.lean#L5-L6

import Mathlib
import Definitions.hex_45.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermSumZeroOfPolynomialIdentity
import Mathlib
import Definitions.hex_0b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermSumZeroOfPolynomialIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.perm_sum_zero_of_polynomial_identity : ∀ (D : ℕ) (E : (Fin D → Fin D) → ℝ), (∀ n : Fin D → ℤ, ∑ a : Fin D → Fin D, (∏ j, (n (a j) : ℝ)) * E a = 0) → ∑ σ : Equiv.Perm (Fin D), E σ = 0 := by sorry
