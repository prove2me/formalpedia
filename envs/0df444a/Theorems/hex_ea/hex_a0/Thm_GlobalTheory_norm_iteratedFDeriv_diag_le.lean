-- Prove2me | Theorems.hex_ea.hex_a0.Thm_GlobalTheory_norm_iteratedFDeriv_diag_le
-- name    : GlobalTheory.norm_iteratedFDeriv_diag_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:33:54.427676+00:00
-- url     : https://prove2.me/theorems/eaa006fc-7603-4fbd-ae8a-1600ced33ee9
-- title:
--   Global Theory: norm iterated FDeriv diag le
-- statement:
--   The Global Theory construction uses the norm iterated FDeriv diag le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorPartialSumDerivBound.lean#L7-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorPartialSumDerivBound.lean#L7-L29

import Mathlib
import Definitions.hex_ef.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorPartialSumDerivBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
open GlobalTheory

theorem GlobalTheory.norm_iteratedFDeriv_diag_le {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ} (f : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) F)
    (a : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ a (fun y => f (fun _ => y)) x‖ ≤ (j.descFactorial a : ℝ) * ‖f‖ * ‖x‖ ^ (j - a) := by sorry
