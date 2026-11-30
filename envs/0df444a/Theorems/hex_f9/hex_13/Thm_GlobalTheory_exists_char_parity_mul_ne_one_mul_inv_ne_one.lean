-- Prove2me | Theorems.hex_f9.hex_13.Thm_GlobalTheory_exists_char_parity_mul_ne_one_mul_inv_ne_one
-- name    : GlobalTheory.exists_char_parity_mul_ne_one_mul_inv_ne_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:23.970798+00:00
-- url     : https://prove2.me/theorems/f913d33c-473c-5d3b-832a-b4377c315459
-- title:
--   Global Theory: exists char parity mul ne one mul inv ne one
-- statement:
--   The Global Theory construction uses the exists char parity mul ne one mul inv ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCharParityMulNeOneMulInvNeOne.lean#L5-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCharParityMulNeOneMulInvNeOne.lean#L5-L93

import Mathlib
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharParityMulNeOneMulInvNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_char_parity_mul_ne_one_mul_inv_ne_one : ∀ (N r : ℕ) (χ : DirichletCharacter ℂ N) (sg : ℂ), 0 < N → r.Prime → 7 ≤ r → r ∣ N → (sg = 1 ∨ sg = -1) → ∃ θ : DirichletCharacter ℂ N, θ (-1) = sg ∧ θ * χ ≠ 1 ∧ θ * χ⁻¹ ≠ 1 := by sorry
