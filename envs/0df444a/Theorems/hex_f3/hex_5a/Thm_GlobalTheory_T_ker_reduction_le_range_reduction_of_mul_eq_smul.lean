-- Prove2me | Theorems.hex_f3.hex_5a.Thm_GlobalTheory_T_ker_reduction_le_range_reduction_of_mul_eq_smul
-- name    : GlobalTheory.T.ker_reduction_le_range_reduction_of_mul_eq_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:04:23.226845+00:00
-- url     : https://prove2.me/theorems/f35a9da4-5b73-5e0d-ab56-06de941666a1
-- title:
--   T: ker reduction le range reduction of mul eq smul
-- statement:
--   The T construction uses the ker reduction le range reduction of mul eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KerReductionLeRangeReductionOfMulEqSmulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KerReductionLeRangeReductionOfMulEqSmulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_32.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmul
import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_b6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ker_reduction_le_range_reduction_of_mul_eq_smul : ∀ {O : Type} [CommRing O] [IsDomain O] {k : Type} [Field k] (r : O →+* k), Function.Surjective r → ∀ {n : ℕ} (M N : Matrix (Fin n) (Fin n) O) (π : O), π ≠ 0 → (∀ t : O, r t = 0 → ∃ s, t = π * s) → M * N = π • (1 : Matrix (Fin n) (Fin n) O) → ∀ (v : Fin n → k), N.map r *ᵥ v = 0 → ∃ u, v = M.map r *ᵥ u := by sorry
