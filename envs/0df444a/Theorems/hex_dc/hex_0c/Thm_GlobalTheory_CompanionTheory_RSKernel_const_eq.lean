-- Prove2me | Theorems.hex_dc.hex_0c.Thm_GlobalTheory_CompanionTheory_RSKernel_const_eq
-- name    : GlobalTheory.CompanionTheory.RSKernel.const_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:33.116721+00:00
-- url     : https://prove2.me/theorems/dc0c6950-04f3-527a-b632-028bd4eba2e0
-- title:
--   RSKernel: const eq
-- statement:
--   The RSKernel construction uses the const eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L75-L92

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

theorem GlobalTheory.CompanionTheory.RSKernel.const_eq (ν c : Fˣ →* ℂˣ) (s : ℂ) (u : Fˣ) :
    ((modulus (u : F) : ℝ) : ℂ) * (chF (ν * c) (s - 1) (u : F) * chF (ν⁻¹ * c) (s - 1) (u : F) *
      chF c⁻¹ (-s) (u : F)) = chF c (s - 1) (u : F) := by sorry
