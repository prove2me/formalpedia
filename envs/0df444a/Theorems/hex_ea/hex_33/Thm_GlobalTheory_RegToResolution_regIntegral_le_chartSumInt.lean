-- Prove2me | Theorems.hex_ea.hex_33.Thm_GlobalTheory_RegToResolution_regIntegral_le_chartSumInt
-- name    : GlobalTheory.RegToResolution.regIntegral_le_chartSumInt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:09:48.164217+00:00
-- url     : https://prove2.me/theorems/ea3344fb-34a3-4695-87a4-6b9d44b3676f
-- title:
--   Reg To Resolution: reg Integral le chart Sum Int
-- statement:
--   The Reg To Resolution construction uses the reg Integral le chart Sum Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L239-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L239-L367

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegToResolution
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.TruncCoord
open scoped ENNReal
noncomputable section

theorem GlobalTheory.RegToResolution.regIntegral_le_chartSumInt :
    ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (Z : Set X) (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (S V : Set X),
    Set.range μ = Z → A.IsAnalyticSubset S → Z ⊆ closure (Z \ S) → Set.InjOn μ (μ ⁻¹' S)ᶜ →
    (∀ y, y ∉ μ ⁻¹' S → ∀ j, y ∈ (B.chart j).source → ∀ v : Fin n → ℂ,
      fderiv ℂ (fun w => A.chart (chartIdx A (μ y)) (μ ((B.chart j).symm w))) (B.chart j y) v = 0 →
        v = 0) →
    (∀ y, ∃ χ : OpenPartialHomeomorph Y (Fin n → ℂ), IsCompatChart B χ ∧ y ∈ χ.source ∧
      ∃ J : Finset (Fin n), μ ⁻¹' S ∩ χ.source = {w ∈ χ.source | ∃ a ∈ J, χ w a = 0}) →
    ∀ Φ : LocPot X, (∀ x, x ∉ V → ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ Φ.U x ∧ A.SmoothOn O (Φ.φ x)) →
    ∀ f : X → ℝ≥0∞,
    regIntegral A Z n Φ (regularLocus A Z n \ V) f ≤
      chartSumInt B (Φ.pullback μ hμ.1) (μ ⁻¹' V)ᶜ (fun y => f (μ y)) := by sorry
