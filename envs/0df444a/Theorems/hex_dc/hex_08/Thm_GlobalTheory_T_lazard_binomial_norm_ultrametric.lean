-- Prove2me | Theorems.hex_dc.hex_08.Thm_GlobalTheory_T_lazard_binomial_norm_ultrametric
-- name    : GlobalTheory.T.lazard_binomial_norm_ultrametric
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:38:25.650287+00:00
-- url     : https://prove2.me/theorems/dc08b1ed-9c49-598b-bf5d-1ba6804c09a5
-- title:
--   T: lazard binomial norm ultrametric
-- statement:
--   The T construction uses the lazard binomial norm ultrametric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LazardBinomialNormUltrametricStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LazardBinomialNormUltrametricStatement.lean#L6-L7

import Mathlib
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametric
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lazard_binomial_norm_ultrametric : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] (l : ℕ), l.Prime → ‖(l : K)‖ < 1 → ∀ (a : K) (n : ℕ), 2 ≤ n → (∀ k, 0 < k → k < n → ‖a * (n.choose k : K)‖ ≤ ‖(l : K)‖) → ‖a‖ ≤ ‖(l : K)‖ ∨ (‖a‖ ≤ 1 ∧ ∃ i : ℕ, 0 < i ∧ n = l ^ i) := by sorry
