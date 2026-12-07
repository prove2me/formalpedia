-- Prove2me | Theorems.hex_e9.hex_3f.Thm_GlobalTheory_CompanionTheory_LFUDom_sum_negCharC_residue_eq_zero
-- name    : GlobalTheory.CompanionTheory.LFUDom.sum_negCharC_residue_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:20.393675+00:00
-- url     : https://prove2.me/theorems/e93f3c31-a6d1-5068-ac89-bef1b9f0dc62
-- title:
--   LFUDom: sum neg Char C residue eq zero
-- statement:
--   The LFUDom construction uses the sum neg Char C residue eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DigitCharacterSumValues.lean#L50-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DigitCharacterSumValues.lean#L50-L66

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_4d.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DigitCharacterSumValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFUDom.sum_negCharC_residue_eq_zero {ψ : AddChar F Circle} (hψ : Ad3.IsStd ψ) :
    ∑ x : 𝓀[F], negCharC ψ ((residueLift F x : F) * (GLnLocal.uniformizer F : F)⁻¹) = 0 := by sorry
