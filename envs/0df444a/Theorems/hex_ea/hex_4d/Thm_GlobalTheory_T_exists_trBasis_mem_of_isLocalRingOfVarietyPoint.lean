-- Prove2me | Theorems.hex_ea.hex_4d.Thm_GlobalTheory_T_exists_trBasis_mem_of_isLocalRingOfVarietyPoint
-- name    : GlobalTheory.T.exists_trBasis_mem_of_isLocalRingOfVarietyPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:28:18.660468+00:00
-- url     : https://prove2.me/theorems/ea4d2547-9dff-5fc1-8656-8be5123ce85f
-- title:
--   T: exists tr Basis mem of is Local Ring Of Variety Point
-- statement:
--   The T construction uses the exists tr Basis mem of is Local Ring Of Variety Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTrBasisMemOfIsLocalRingOfVarietyPointStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTrBasisMemOfIsLocalRingOfVarietyPointStatement.lean#L8-L10

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTrBasisMemOfIsLocalRingOfVarietyPoint
import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_a5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTrBasisMemOfIsLocalRingOfVarietyPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FieldPair
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_trBasis_mem_of_isLocalRingOfVarietyPoint : ∀ {K : Type} [Field K] (c : ℂ →+* K) (R : Subring K) (n : ℕ), IsLocModel c R →
    (∃ x : Fin n → K, TrBasis c x) → ∃ xi : Fin n → R, TrBasis c (fun j => (xi j : K)) := by sorry
