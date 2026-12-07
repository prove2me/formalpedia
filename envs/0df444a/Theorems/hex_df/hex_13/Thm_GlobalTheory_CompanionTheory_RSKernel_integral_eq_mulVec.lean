-- Prove2me | Theorems.hex_df.hex_13.Thm_GlobalTheory_CompanionTheory_RSKernel_integral_eq_mulVec
-- name    : GlobalTheory.CompanionTheory.RSKernel.integral_eq_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:53.51594+00:00
-- url     : https://prove2.me/theorems/df135d13-ae23-5727-a241-ea3e226b4a1f
-- title:
--   RSKernel: integral eq mul Vec
-- statement:
--   The RSKernel construction uses the integral eq mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L128-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L128-L144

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
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSKernel.integral_eq_mulVec (ψ : AddChar F Circle) (M : Matrix (Fin 2) (Fin 2) F) (hM : M.det ≠ 0)
    (f : (Fin 2 → F) → ℂ) :
    ∫ x, f x ∂m2 ψ = ((modulus M.det : ℝ) : ℂ) * ∫ x, f (M *ᵥ x) ∂m2 ψ := by sorry
