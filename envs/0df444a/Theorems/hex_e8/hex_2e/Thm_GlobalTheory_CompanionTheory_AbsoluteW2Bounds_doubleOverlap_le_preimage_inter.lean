-- Prove2me | Theorems.hex_e8.hex_2e.Thm_GlobalTheory_CompanionTheory_AbsoluteW2Bounds_doubleOverlap_le_preimage_inter
-- name    : GlobalTheory.CompanionTheory.AbsoluteW2Bounds.doubleOverlap_le_preimage_inter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:46:31.759414+00:00
-- url     : https://prove2.me/theorems/e82ec768-9f9a-52f9-b985-30e4d5f353fa
-- title:
--   Absolute W2 Bounds: double Overlap le preimage inter
-- statement:
--   The Absolute W2 Bounds construction uses the double Overlap le preimage inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteBoundComplex.lean#L23-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteBoundComplex.lean#L23-L54

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_ef.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminormStatement
import Definitions.hex_18.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLeStatement
import Definitions.hex_07.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegralStatement
import Definitions.hex_61.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPowStatement
import Definitions.hex_f6.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecompositionStatement
import Definitions.hex_dc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnitsStatement
import Definitions.hex_0c.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableUnitNormPowDecayStatement
import Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbsoluteW2Bounds

theorem GlobalTheory.CompanionTheory.AbsoluteW2Bounds.doubleOverlap_le_preimage_inter {C1 c e : ℝ} {N : ℕ} (hC1 : 0 ≤ C1) (hc : 0 ≤ c)
    (b1 : ∀ (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x ξ : ℂ), ‖sF f x ξ‖ ≤ C1 * pS N f * (dd x * dd ξ))
    (b5 : ∀ A D : ℂ, A ≠ 0 → D ≠ 0 →
      Integrable (fun t : ℂ => (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹)) ∧
      ∫ t : ℂ, (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹) ≤ c * (‖A‖ / ‖D‖) ^ (-e))
    (k : ℕ) (f f' : SchwartzMap (Fin 2 → ℂ) ℂ) (κ : Matrix (Fin 2) (Fin 2) ℂ) (A B D : ℂ)
    (hA : A ≠ 0) (hD : D ≠ 0) (hκ : ‖κ.det‖ = 1) (hf : ∀ v, f' v = f (Matrix.vecMul v κ)) :
    ‖W2 k f (!![A, B; 0, D] * κ)‖ ≤ C1 * pS N f' * c * (‖A‖ / ‖D‖) ^ (1 - e) := by sorry
