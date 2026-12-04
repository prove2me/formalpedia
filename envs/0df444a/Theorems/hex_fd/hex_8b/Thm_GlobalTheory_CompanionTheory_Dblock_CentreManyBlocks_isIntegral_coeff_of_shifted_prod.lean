-- Prove2me | Theorems.hex_fd.hex_8b.Thm_GlobalTheory_CompanionTheory_Dblock_CentreManyBlocks_isIntegral_coeff_of_shifted_prod
-- name    : GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks.isIntegral_coeff_of_shifted_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:31:44.669004+00:00
-- url     : https://prove2.me/theorems/fd8b4e1b-e6dc-5cca-baec-875b123ef484
-- title:
--   Centre Many Blocks: is Integral coeff of shifted prod
-- statement:
--   The Centre Many Blocks construction uses the is Integral coeff of shifted prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/GlRelationsDerivativePreserved.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/GlRelationsDerivativePreserved.lean#L14-L41

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_f9.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliPolynomialCoefficientsIdeal
import Definitions.hex_4b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficients
import Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommute
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_66.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreserved
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks
open GlobalTheory.CompanionTheory.Dblock.CentreBlocks

theorem GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks.isIntegral_coeff_of_shifted_prod {ι : Type} [DecidableEq ι] {A : Type} [CommRing A]
    [Algebra ℂ A] (P : ι → A[X]) (c : ι → ℂ) (s : Finset ι) :
    (∀ i ∈ s, (P i).Monic) →
    (∀ u : ℂ, IsIntegral ℂ (∏ i ∈ s, (P i).eval (algebraMap ℂ A (u + c i)))) →
    ∀ i ∈ s, ∀ k, IsIntegral ℂ ((P i).coeff k) := by sorry
