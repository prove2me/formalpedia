-- Prove2me | Theorems.hex_f3.hex_f4.Thm_GlobalTheory_T_exists_coeff_hasSum_untiltFrobeniusCombination
-- name    : GlobalTheory.T.exists_coeff_hasSum_untiltFrobeniusCombination
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:41:35.518022+00:00
-- url     : https://prove2.me/theorems/f3f4deef-0267-57b9-a7ba-ca41653865da
-- title:
--   T: exists coeff has Sum untilt Frobenius Combination
-- statement:
--   The T construction uses the exists coeff has Sum untilt Frobenius Combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoeffHasSumUntiltFrobeniusCombinationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoeffHasSumUntiltFrobeniusCombinationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffHasSumUntiltFrobeniusCombination
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_8d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffHasSumUntiltFrobeniusCombinationStatement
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

theorem GlobalTheory.T.exists_coeff_hasSum_untiltFrobeniusCombination : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (μ : Fin h → ℂ_[l]), 1 ≤ h → μ ≠ 0 → ∃ m : ℤ → ℂ_[l], (∀ k, m k = (l : ℂ_[l]) * m (k + h)) ∧ (∃ k, m k ≠ 0) ∧ ∀ x : Fl l, ‖sh x‖ < 1 → HasSum (fun k : ℤ => m k * sh (pw k x)) (∑ i : Fin h, μ i * lam h i x) := by sorry
