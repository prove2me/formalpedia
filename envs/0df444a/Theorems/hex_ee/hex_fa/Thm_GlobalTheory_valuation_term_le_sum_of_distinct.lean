-- Prove2me | Theorems.hex_ee.hex_fa.Thm_GlobalTheory_valuation_term_le_sum_of_distinct
-- name    : GlobalTheory.valuation_term_le_sum_of_distinct
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:15.398318+00:00
-- url     : https://prove2.me/theorems/eefab7b5-780d-4424-af3d-cb83b6e1e2c7
-- title:
--   Global Theory: valuation term le sum of distinct
-- statement:
--   The Global Theory construction uses the valuation term le sum of distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralPolyOfPrimitiveRootTotallyRamified.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralPolyOfPrimitiveRootTotallyRamified.lean#L7-L34

import Mathlib
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralPolyOfPrimitiveRootTotallyRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.valuation_term_le_sum_of_distinct {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation Ω Γ) (s : Finset ℕ) (f : ℕ → Ω)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → v (f i) ≠ v (f j)) :
    ∀ j ∈ s, v (f j) ≤ v (∑ i ∈ s, f i) := by sorry
