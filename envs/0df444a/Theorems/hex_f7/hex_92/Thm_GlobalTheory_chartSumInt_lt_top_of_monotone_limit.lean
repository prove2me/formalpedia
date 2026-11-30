-- Prove2me | Theorems.hex_f7.hex_92.Thm_GlobalTheory_chartSumInt_lt_top_of_monotone_limit
-- name    : GlobalTheory.chartSumInt_lt_top_of_monotone_limit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:19:27.155812+00:00
-- url     : https://prove2.me/theorems/f79239a2-2cb6-583f-b16f-d51ce19156d3
-- title:
--   Global Theory: chart Sum Int lt top of monotone limit
-- statement:
--   The Global Theory construction uses the chart Sum Int lt top of monotone limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereExhaustionLimit.lean#L38-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereExhaustionLimit.lean#L38-L95

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory

theorem GlobalTheory.chartSumInt_lt_top_of_monotone_limit : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (n : ℕ) (Y : Type)
    [TopologicalSpace Y] (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (P : LocPot X)
    (Ψ : ℕ → LocPot X) (O : ℕ → Set X) (a : ℕ → ℝ) (G : Set Y) (g : Y → ℝ≥0∞) (C : ℝ≥0∞),
    (∀ R, IsPotential A (Ψ R)) → (∀ R, IsOpen (O R)) → Monotone O →
    (∀ R x, ∀ y ∈ O R, (Ψ R).φ x y = P.φ x y + a R) → (∀ y ∈ G, ∃ R, μ y ∈ O R) →
    (∀ [MeasurableSpace Y] [BorelSpace Y], Measurable g) → C < ∞ →
    (∀ R, chartSumInt B ((Ψ R).pullback μ hμ.1) Set.univ g ≤ C) →
    chartSumInt B (P.pullback μ hμ.1) G g < ∞ := by sorry
