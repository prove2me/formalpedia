-- Prove2me | Theorems.hex_fa.hex_d0.Thm_GlobalTheory_CompanionTheory_PeriodLimit_finite_sum_sq_le
-- name    : GlobalTheory.CompanionTheory.PeriodLimit.finite_sum_sq_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:16:49.600071+00:00
-- url     : https://prove2.me/theorems/fad0cca4-1d85-4aea-b09d-e23872d4c634
-- title:
--   Period Limit: finite sum sq le
-- statement:
--   The Period Limit construction uses the finite sum sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L92-L102

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PeriodLimit

theorem GlobalTheory.CompanionTheory.PeriodLimit.finite_sum_sq_le {g : ℕ} (M : ℝ) :
    {v : Fin g → ℤ | ∑ k, (v k : ℝ) ^ 2 ≤ M}.Finite := by sorry
