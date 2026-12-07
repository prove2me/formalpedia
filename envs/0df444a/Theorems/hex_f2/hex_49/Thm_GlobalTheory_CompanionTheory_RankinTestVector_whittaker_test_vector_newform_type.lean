-- Prove2me | Theorems.hex_f2.hex_49.Thm_GlobalTheory_CompanionTheory_RankinTestVector_whittaker_test_vector_newform_type
-- name    : GlobalTheory.CompanionTheory.RankinTestVector.whittaker_test_vector_newform_type
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:51.468905+00:00
-- url     : https://prove2.me/theorems/f249b35f-7783-5198-91e6-eade9385ab1b
-- title:
--   Rankin Test Vector: whittaker test vector newform type
-- statement:
--   The Rankin Test Vector construction uses the whittaker test vector newform type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L432-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L432-L470

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinTestVector.whittaker_test_vector_newform_type {ψ : AddChar F Circle} (hψ : IsStd ψ) {μ₁ μ₂ : Fˣ →* ℂˣ} (h₁ : IsUnit1 μ₁)
    (h₂ : IsUnit1 μ₂) (hu : IsUnramifiedChar μ₂) (hn : 1 ≤ quasiCharConductor μ₁)
    (hcard : ∀ (ϖ : Fˣ) (B : Finset F), Ad3.R.Reps ϖ B → B.card = residueCard F) :
    Ad3.R.TypeU (μ₁ * μ₂) (quasiCharConductor μ₁)
      ((Real.sqrt (residueCard F) : ℝ) * ((μ₂ (unifUnit F) : ℂˣ) : ℂ))
      (W2 ψ μ₁ μ₂ (phi0 (quasiCharConductor μ₁) μ₁)) := by sorry
