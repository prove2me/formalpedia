-- Prove2me | Theorems.hex_ef.hex_22.Thm_GlobalTheory_CompanionTheory_RSFT_GaussPlane_norm_mixedToEuclideanConj_sq_rat
-- name    : GlobalTheory.CompanionTheory.RSFT.GaussPlane.norm_mixedToEuclideanConj_sq_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:48.818411+00:00
-- url     : https://prove2.me/theorems/ef22c3f2-e7f1-56c1-97f6-41d020d2e2d3
-- title:
--   Gauss Plane: norm mixed To Euclidean Conj sq rat
-- statement:
--   The Gauss Plane construction uses the norm mixed To Euclidean Conj sq rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMixedToEuclideanConjSqRat.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMixedToEuclideanConjSqRat.lean#L34-L40

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_8f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSFT GlobalTheory.CompanionTheory.RSFT.GaussPlane
open NumberField.mixedEmbedding
open scoped FourierTransform RealInnerProductSpace

theorem GlobalTheory.CompanionTheory.RSFT.GaussPlane.norm_mixedToEuclideanConj_sq_rat (x : mixedSpace ℚ) :
    ‖mixedToEuclideanConj ℚ x‖ ^ 2 = ∑ w, x.1 w ^ 2 := by sorry
