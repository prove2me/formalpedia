-- Prove2me | Theorems.hex_ed.hex_de.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_fourier_eq
-- name    : GlobalTheory.CompanionTheory.RSFT.Assemble.fourier_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:27.346624+00:00
-- url     : https://prove2.me/theorems/edded6ff-012e-57ff-b610-558015834694
-- title:
--   Assemble: fourier eq
-- statement:
--   The Assemble construction uses the fourier eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SymplecticFourierGaussian.lean#L298-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SymplecticFourierGaussian.lean#L298-L311

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_8f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
import Definitions.hex_f5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeAbsNormUnitsPrimeIdealUnit
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierCosetIndValBall
import Definitions.hex_25.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R GlobalTheory.CompanionTheory.RSFT
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSFT GlobalTheory.CompanionTheory.RSFT.Assemble

theorem GlobalTheory.CompanionTheory.RSFT.Assemble.fourier_eq (hB : B0) (γ : 𝓢(Fin 2 → mixedEmbedding.mixedSpace ℚ, ℂ)) (hγ : IsGauss γ) (S : Finset Pl)
    (Ψ : ∀ v : S, (Fin 2 → Qv v.1) → ℂ) (hΨ : ∀ v, SB (Ψ v)) (r : Fin 2 → 𝔸[ℚ]) :
    sFA (tst γ S Ψ) r = tst γ S (fun v => sF (localAdelicChar ℚ v.1) (Ψ v)) r := by sorry
