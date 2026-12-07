-- Prove2me | Theorems.hex_f1.hex_de.Thm_GlobalTheory_CompanionTheory_RSKernel_sF_comp
-- name    : GlobalTheory.CompanionTheory.RSKernel.sF_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:25.776268+00:00
-- url     : https://prove2.me/theorems/f1de4db6-dc0e-59d1-a354-0c0482353998
-- title:
--   RSKernel: s F comp
-- statement:
--   The RSKernel construction uses the s F comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L146-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L146-L152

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

theorem GlobalTheory.CompanionTheory.RSKernel.sF_comp (ψ : AddChar F Circle) (Ψ : (Fin 2 → F) → ℂ) (r₁ r₃ v : Fin 2 → F)
    (hD : dt r₁ r₃ ≠ 0) :
    sF ψ Ψ (mt r₁ r₃ *ᵥ v) = ((modulus (dt r₁ r₃) : ℝ) : ℂ) *
      ∫ r', Ψ (mt r₁ r₃ *ᵥ r') * (ψ (r' 0 * (sw (dt r₁ r₃) *ᵥ v) 0 + r' 1 * (sw (dt r₁ r₃) *ᵥ v) 1) : ℂ) ∂m2 ψ := by sorry
