-- Prove2me | Theorems.hex_ec.hex_5b.Thm_GlobalTheory_exists_right_div_upperTriangular_prime_det
-- name    : GlobalTheory.exists_right_div_upperTriangular_prime_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:26.436901+00:00
-- url     : https://prove2.me/theorems/ec5b0261-8533-44db-8796-6ec909011838
-- title:
--   Global Theory: exists right div upper Triangular prime det
-- statement:
--   The Global Theory construction uses the exists right div upper Triangular prime det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntMatrixPrimeDetCosetRepresentatives.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntMatrixPrimeDetCosetRepresentatives.lean#L9-L17

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_20.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory

theorem GlobalTheory.exists_right_div_upperTriangular_prime_det (q : ℕ) (m : Matrix (Fin 2) (Fin 2) ℤ) (k : ℕ)
    (h1 : (q : ℤ) ∣ m 0 1 - m 0 0 * k) (h2 : (q : ℤ) ∣ m 1 1 - m 1 0 * k) :
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, g * !![1, (k : ℤ); 0, (q : ℤ)] = m := by sorry
