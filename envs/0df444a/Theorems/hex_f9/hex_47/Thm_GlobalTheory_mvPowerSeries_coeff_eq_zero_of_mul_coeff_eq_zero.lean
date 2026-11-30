-- Prove2me | Theorems.hex_f9.hex_47.Thm_GlobalTheory_mvPowerSeries_coeff_eq_zero_of_mul_coeff_eq_zero
-- name    : GlobalTheory.mvPowerSeries_coeff_eq_zero_of_mul_coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:46:08.577074+00:00
-- url     : https://prove2.me/theorems/f947f596-40b9-4e89-bb4b-7f16349c47d8
-- title:
--   Global Theory: mv Power Series coeff eq zero of mul coeff eq zero
-- statement:
--   The Global Theory construction uses the mv Power Series coeff eq zero of mul coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesCoeffEqZeroOfMulCoeffEqZero.lean#L5-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesCoeffEqZeroOfMulCoeffEqZero.lean#L5-L21

import Mathlib
import Definitions.hex_1f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesCoeffEqZeroOfMulCoeffEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.mvPowerSeries_coeff_eq_zero_of_mul_coeff_eq_zero :
    ∀ (F : Type) [Field F] (σ : Type) [Fintype σ] (h : MvPowerSeries σ F), h ≠ 0 → ∃ k : ℕ, ∀ (m : ℕ) (u : MvPowerSeries σ F), (∀ e : σ →₀ ℕ, e.degree ≤ m → MvPowerSeries.coeff e (h * u) = 0) → ∀ e : σ →₀ ℕ, e.degree + k ≤ m → MvPowerSeries.coeff e u = 0 := by sorry
