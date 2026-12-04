-- Prove2me | Theorems.hex_f9.hex_77.Thm_GlobalTheory_CompanionTheory_RgStepFam_step_left
-- name    : GlobalTheory.CompanionTheory.RgStepFam.step_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:04:47.18662+00:00
-- url     : https://prove2.me/theorems/f9774cbc-7d5f-524b-afff-6f94ec03ef80
-- title:
--   Rg Step Fam: step left
-- statement:
--   The Rg Step Fam construction uses the step left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L268-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L268-L341

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_Curves
import Definitions.hex_b9.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyInduction
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step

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
variable {X : GMod n} {ι : Type} {c : ι → X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)}

theorem GlobalTheory.CompanionTheory.RgStepFam.step_left (hc : IsCoefFam ε X c) (z : ℂ) (i : ι) (j : Fin n) :
    ∃ l : Fin n → Fin n → (ι × Fin n) →₀ ℂ, ∀ (a b : Fin n) (u : (step X z).V) (g : Matrix (Fin n) (Fin n) ℂ),
      Formalism.REAL.inUJ ε g →
      stepCoef X z (c i) j ((step X z).E a b u) g = ∑ c', ∑ d,
        (g * Matrix.single a b (1 : ℂ) * g⁻¹ : Matrix (Fin n) (Fin n) ℂ) c' d *
          (l c' d).sum fun q r => r * stepCoef X z (c q.1) q.2 u g := by sorry
