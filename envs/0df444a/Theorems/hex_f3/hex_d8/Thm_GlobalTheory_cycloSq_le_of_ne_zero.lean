-- Prove2me | Theorems.hex_f3.hex_d8.Thm_GlobalTheory_cycloSq_le_of_ne_zero
-- name    : GlobalTheory.cycloSq_le_of_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:47.424803+00:00
-- url     : https://prove2.me/theorems/f3d80245-0ad0-4701-ab8e-069dda375844
-- title:
--   Global Theory: cyclo Sq le of ne zero
-- statement:
--   The Global Theory construction uses the cyclo Sq le of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclotomicSumNormSqEqOneSingleNonzero.lean#L126-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclotomicSumNormSqEqOneSingleNonzero.lean#L126-L153

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclotomicSumNormSqEqOneSingleNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory

theorem GlobalTheory.cycloSq_le_of_ne_zero {l : ℕ} (hl : 1 < l) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l)
    (f : ℕ → ℤ) (hc : ∑ a ∈ Finset.range l, (f a : ℂ) * ζ ^ a ≠ 0) :
    (l : ℤ) ≤ ∑ a ∈ Finset.range l, ∑ b ∈ Finset.range l, (f a - f b) ^ 2 := by sorry
