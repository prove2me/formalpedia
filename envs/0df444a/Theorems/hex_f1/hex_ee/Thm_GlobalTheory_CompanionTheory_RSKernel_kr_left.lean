-- Prove2me | Theorems.hex_f1.hex_ee.Thm_GlobalTheory_CompanionTheory_RSKernel_kr_left
-- name    : GlobalTheory.CompanionTheory.RSKernel.kr_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:23.013436+00:00
-- url     : https://prove2.me/theorems/f1ee573c-b965-5b42-8253-d8b154b9b461
-- title:
--   RSKernel: kr left
-- statement:
--   The RSKernel construction uses the kr left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L109-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L109-L117

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_62.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfTrivialInteger
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_81.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFunctionalEquationOfTwoVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RSKernel.kr_left (ν c : Fˣ →* ℂˣ) (s : ℂ) (r₁ r₃ v : Fin 2 → F) :
    Kr ν c⁻¹ (1 - s) r₁ (mt r₁ r₃ *ᵥ v) r₃ = chF c (s - 1) (dt r₁ r₃) *
      (chF (ν⁻¹ * c)⁻¹ (-s) ((sw (dt r₁ r₃) *ᵥ v) 0) * chF (ν * c)⁻¹ (-s) ((sw (dt r₁ r₃) *ᵥ v) 1)) := by sorry
