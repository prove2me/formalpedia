-- Prove2me | Theorems.hex_fc.hex_4c.Thm_GlobalTheory_T_lSeries_squares_eq_shift
-- name    : GlobalTheory.T.lSeries_squares_eq_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:29:42.885075+00:00
-- url     : https://prove2.me/theorems/fc4cc268-98b3-48d6-bfc4-c263b659c90f
-- title:
--   T: l Series squares eq shift
-- statement:
--   The T construction uses the l Series squares eq shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesSquaresEqStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesSquaresEqStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSquaresEq
import Mathlib
import Definitions.hex_89.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSquaresEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lSeries_squares_eq_shift : ∀ (e : ℕ) (χ ψ θ : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → (∀ n, ‖χ n‖ ≤ 1 ∧ ‖ψ n‖ ≤ 1 ∧ ‖θ n‖ ≤ 1) → LSeriesSummable (fun n : ℕ => if Nat.sqrt n * Nat.sqrt n = n then χ (Nat.sqrt n) * ψ (Nat.sqrt n) * θ (Nat.sqrt n) * (Nat.sqrt n : ℂ) ^ (3 * e - 1) else 0) (((2 * (e : ℝ) + s : ℝ)) : ℂ) ∧ LSeries (fun n : ℕ => if Nat.sqrt n * Nat.sqrt n = n then χ (Nat.sqrt n) * ψ (Nat.sqrt n) * θ (Nat.sqrt n) * (Nat.sqrt n : ℂ) ^ (3 * e - 1) else 0) (((2 * (e : ℝ) + s : ℝ)) : ℂ) = LSeries (fun n => χ n * ψ n * θ n) ((e + 1 : ℕ) + 2 * s) := by sorry
