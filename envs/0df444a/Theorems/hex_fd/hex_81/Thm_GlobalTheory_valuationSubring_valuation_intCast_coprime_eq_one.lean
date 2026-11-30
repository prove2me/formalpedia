-- Prove2me | Theorems.hex_fd.hex_81.Thm_GlobalTheory_valuationSubring_valuation_intCast_coprime_eq_one
-- name    : GlobalTheory.valuationSubring_valuation_intCast_coprime_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:50.121796+00:00
-- url     : https://prove2.me/theorems/fd818f96-b164-43cf-862f-7f5204556c40
-- title:
--   Global Theory: valuation Subring valuation int Cast coprime eq one
-- statement:
--   The Global Theory construction uses the valuation Subring valuation int Cast coprime eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetPrimesMemValuationSubringOver.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetPrimesMemValuationSubringOver.lean#L16-L33

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_37.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetPrimesMemValuationSubringOver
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

theorem GlobalTheory.valuationSubring_valuation_intCast_coprime_eq_one {F : Type} [Field F] (V : ValuationSubring F)
    {q : ℕ} (hq : ((q : ℕ) : F) ∈ V.nonunits) {n : ℤ} (hn : IsCoprime n (q : ℤ)) :
    V.valuation (n : F) = 1 := by sorry
