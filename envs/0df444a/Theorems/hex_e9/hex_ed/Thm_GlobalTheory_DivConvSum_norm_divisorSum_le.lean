-- Prove2me | Theorems.hex_e9.hex_ed.Thm_GlobalTheory_DivConvSum_norm_divisorSum_le
-- name    : GlobalTheory.DivConvSum.norm_divisorSum_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:19.127146+00:00
-- url     : https://prove2.me/theorems/e9ed7993-2507-5611-a13e-06f831242adc
-- title:
--   Div Conv Sum: norm divisor Sum le
-- statement:
--   The Div Conv Sum construction uses the norm divisor Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LSeriesSummableMulDivisorSum.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LSeriesSummableMulDivisorSum.lean#L7-L24

import Mathlib
import Definitions.hex_3d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableCardDivisorsSqDivOneAddRpow
import Definitions.hex_78.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableMulDivisorSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
open GlobalTheory GlobalTheory.DivConvSum

theorem GlobalTheory.DivConvSum.norm_divisorSum_le (k n : ℕ) (ψ θ : ℕ → ℂ) (h : ∀ n, ‖ψ n‖ ≤ 1 ∧ ‖θ n‖ ≤ 1) :
    ‖∑ p ∈ n.divisorsAntidiagonal, ψ p.1 * (p.1 : ℂ) ^ k * θ p.2‖
      ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ k := by sorry
