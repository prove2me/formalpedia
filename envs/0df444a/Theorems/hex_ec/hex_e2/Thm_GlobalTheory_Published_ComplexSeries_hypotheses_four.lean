-- Prove2me | Theorems.hex_ec.hex_e2.Thm_GlobalTheory_Published_ComplexSeries_hypotheses_four
-- name    : GlobalTheory.Published.ComplexSeries.hypotheses_four
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:48:27.81619+00:00
-- url     : https://prove2.me/theorems/ece26ff0-4337-5fd3-833c-b287874136a0
-- title:
--   Complex Series: hypotheses four
-- statement:
--   The Complex Series construction uses the hypotheses four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIsotropicFlagLinesUnitaryTwoTwo.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIsotropicFlagLinesUnitaryTwoTwo.lean#L85-L94

import Mathlib
import Definitions.hex_15.hex_c4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ComplexPrincipalSeriesIrreducible
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Definitions.hex_da.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIsotropicFlagLinesUnitaryTwoTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd
open GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ComplexSeries
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}

theorem GlobalTheory.Published.ComplexSeries.hypotheses_four : IsIsoFlag e4 ![2] W4 ∧ (∀ i, 1 ≤ (![2] : Fin 1 → ℕ) i) ∧ IsIsoFlag e4 (fun _ => 1) W4' ∧
    (∀ i, W4 i ∈ Set.range W4') ∧ W4' (Fin.last 2) = W4 (Fin.last 1) ∧
    IsURepOn (mats (leviOne e4 W4' ⊓ slPart e4 W4)) (fun _ => (1 : ℂ →L[ℂ] ℂ)) ∧
    (∃ μ : Measure ↥(KG e4 ⊓ slPart e4 W4), μ.IsHaarMeasure ∧ IsProbabilityMeasure μ) ∧ slPart e4 W4 ≠ ⊥ := by sorry
