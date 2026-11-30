-- Prove2me | Theorems.hex_f4.hex_13.Thm_PositivityTheory_Xgp_t_c_swap
-- name    : PositivityTheory.Xgp.t_c_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:31:48.062129+00:00
-- url     : https://prove2.me/theorems/f413c121-9ea4-539a-9dd1-a5047f43c87e
-- title:
--   Xgp: t c swap
-- statement:
--   The Xgp construction uses the t c swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCSwap.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCSwap.lean#L8-L38

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_66.hex_99.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical

theorem PositivityTheory.Xgp.t_c_swap : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (τ : Ψ) (a b : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → ∃ (k₀ : K) (ca cb : Fin N), M.blk (τ, a) = some k₀ ∧ (ca : ℕ) = lastCol N j a ∧ (cb : ℕ) = ca + 1 ∧ ((ca : ℕ) < N - j ↔ (cb : ℕ) < N - j) ∧ (∑ p, xiCoef τ a p * M.dy p k₀) = -2 ∧ ∀ p, p ≠ (τ, a) → M.dy p k₀ = 0 := by sorry
