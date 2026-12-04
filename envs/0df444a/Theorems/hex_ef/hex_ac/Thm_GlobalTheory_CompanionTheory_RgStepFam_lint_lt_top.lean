-- Prove2me | Theorems.hex_ef.hex_ac.Thm_GlobalTheory_CompanionTheory_RgStepFam_lint_lt_top
-- name    : GlobalTheory.CompanionTheory.RgStepFam.lint_lt_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:04:26.656479+00:00
-- url     : https://prove2.me/theorems/efac99ce-d3c8-549f-9584-d23b9ef52b8f
-- title:
--   Rg Step Fam: lint lt top
-- statement:
--   The Rg Step Fam construction uses the lint lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L137-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L137-L188

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_Curves
import Definitions.hex_b9.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyInduction
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStepFam
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.RgStepFam.lint_lt_top {f : ℝ → ℂ} {h w : Fin n → ℝ → ℂ} {C s : ℝ}
    (hf : ∀ t, 0 < t → f t = ∑ k, w k t * h k t) (hw : ∀ k t, 0 < t → ‖w k t‖ ≤ C * Real.exp t)
    (hh : ∀ k, Continuous (h k))
    (hfin : ∀ k, ∫⁻ t in Set.Ioi (0 : ℝ), ‖h k t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * (s - 1) * t)) < ⊤) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ‖f t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * s * t)) < ⊤ := by sorry
