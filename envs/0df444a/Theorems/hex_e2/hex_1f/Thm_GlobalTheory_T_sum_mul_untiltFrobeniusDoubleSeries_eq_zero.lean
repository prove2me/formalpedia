-- Prove2me | Theorems.hex_e2.hex_1f.Thm_GlobalTheory_T_sum_mul_untiltFrobeniusDoubleSeries_eq_zero
-- name    : GlobalTheory.T.sum_mul_untiltFrobeniusDoubleSeries_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:10.020436+00:00
-- url     : https://prove2.me/theorems/e21f12ab-98db-57fa-b587-cc03a9d6d8e9
-- title:
--   T: sum mul untilt Frobenius Double Series eq zero
-- statement:
--   The T construction uses the sum mul untilt Frobenius Double Series eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumMulUntiltFrobeniusDoubleSeriesEqZeroStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumMulUntiltFrobeniusDoubleSeriesEqZeroStatement.lean#L7-L11

import Mathlib
import Definitions.hex_85.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulUntiltFrobeniusDoubleSeriesEqZero
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_1d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulUntiltFrobeniusDoubleSeriesEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_mul_untiltFrobeniusDoubleSeries_eq_zero : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (μ : Fin h → ℂ_[l]) (i : ℕ) (y : ℕ → Fin h → Fl l) (ρ : ℝ),
    1 ≤ h → ρ < 1 → (∀ k j, ‖sh (y k j)‖ ≤ ρ) →
    HasSum (fun k : ℕ => (l : ℂ_[l]) ^ k * ∑ j, μ j * lam h i (y k j)) 0 →
    ∑ j, μ j * abelian₂ h i (fun k => y k j) = 0 := by sorry
