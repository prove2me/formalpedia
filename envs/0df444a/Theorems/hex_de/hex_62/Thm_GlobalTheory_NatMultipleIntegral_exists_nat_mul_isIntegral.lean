-- Prove2me | Theorems.hex_de.hex_62.Thm_GlobalTheory_NatMultipleIntegral_exists_nat_mul_isIntegral
-- name    : GlobalTheory.NatMultipleIntegral.exists_nat_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:48:03.02352+00:00
-- url     : https://prove2.me/theorems/de62c5ac-2bd5-4f02-9729-e84d95fdc7bc
-- title:
--   Nat Multiple Integral: exists nat mul is Integral
-- statement:
--   The Nat Multiple Integral construction uses the exists nat mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIsIntegral.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIsIntegral.lean#L7-L22

import Mathlib
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatMultipleIntegral
open NumberField

theorem GlobalTheory.NatMultipleIntegral.exists_nat_mul_isIntegral (E : Type) [Field E] [NumberField E] (c : E) :
    ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : E) * c) := by sorry
