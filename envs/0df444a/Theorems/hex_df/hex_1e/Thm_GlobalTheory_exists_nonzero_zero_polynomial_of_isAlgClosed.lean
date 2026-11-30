-- Prove2me | Theorems.hex_df.hex_1e.Thm_GlobalTheory_exists_nonzero_zero_polynomial_of_isAlgClosed
-- name    : GlobalTheory.exists_nonzero_zero_polynomial_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:11.559045+00:00
-- url     : https://prove2.me/theorems/df1efa76-98ff-5185-ad61-43502ae4eda4
-- title:
--   Global Theory: exists nonzero zero polynomial of is Alg Closed
-- statement:
--   The Global Theory construction uses the exists nonzero zero polynomial of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L75-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L75-L122

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open Polynomial TsenCount

theorem GlobalTheory.exists_nonzero_zero_polynomial_of_isAlgClosed (k : Type) [Field k] [IsAlgClosed k] (n d : ℕ)
    (f : MvPolynomial (Fin n) (Polynomial k)) (hf : f.IsHomogeneous d) (hd : 0 < d) (hn : d < n) :
    ∃ x : Fin n → Polynomial k, x ≠ 0 ∧ MvPolynomial.eval x f = 0 := by sorry
