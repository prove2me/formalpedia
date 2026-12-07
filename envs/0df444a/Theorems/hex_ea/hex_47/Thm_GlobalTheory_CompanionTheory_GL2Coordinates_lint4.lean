-- Prove2me | Theorems.hex_ea.hex_47.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_lint4
-- name    : GlobalTheory.CompanionTheory.GL2Coordinates.lint4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:23.331684+00:00
-- url     : https://prove2.me/theorems/ea47474c-8ee6-5da9-ae9e-6b1b1e4eb278
-- title:
--   GL2 Coordinates: lint4
-- statement:
--   The GL2 Coordinates construction uses the lint4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L215-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L215-L223

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Coordinates
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2Coordinates.lint4 (ν : Measure F) [ν.IsAddHaarMeasure] {K : F × F × F × F → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p, K p ∂(ν.prod (ν.prod (ν.prod ν))) = ∫⁻ A, ∫⁻ B, ∫⁻ C, ∫⁻ D, K (A, B, C, D) ∂ν ∂ν ∂ν ∂ν := by sorry
