-- Prove2me | Theorems.hex_dd.hex_aa.Thm_RootFieldNumerics_shift_power_sum_mul
-- name    : RootFieldNumerics.shift_power_sum_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:08:41.989659+00:00
-- url     : https://prove2.me/theorems/ddaa5abe-5ed3-5885-8a8a-3660dfcf5dbc
-- title:
--   Root Field Numerics: shift power sum mul
-- statement:
--   The Root Field Numerics construction uses the shift power sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ShiftPowerSumMul.lean#L51-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ShiftPowerSumMul.lean#L51-L71

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_b1.hex_72.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagDegreeLinearFunctionals
import Definitions.hex_f3.hex_15.Def_Development_WeilBound_CoreStatements_FlagImmersions_DegFlPowerSumMul
import Definitions.hex_58.hex_7e.Def_Development_WeilBound_CoreStatements_FlagImmersions_ShiftPowerSumMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics

theorem RootFieldNumerics.shift_power_sum_mul : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (τ σ : Ψ) (k : ℕ) (Q : RP Ψ N), 1 ≤ k → Sh j σ (pk τ k * Q) = (if σ = τ then k * degFl (pkLow j τ (k - 1) * Q) else 0) ∧ Tot σ (pk τ k * Q) = (if σ = τ ∧ k = 1 then N * degFl Q else 0) := by sorry
