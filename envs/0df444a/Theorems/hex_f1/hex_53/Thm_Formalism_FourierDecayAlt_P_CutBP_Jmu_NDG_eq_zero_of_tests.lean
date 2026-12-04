-- Prove2me | Theorems.hex_f1.hex_53.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_eq_zero_of_tests
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.eq_zero_of_tests
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:21:16.648672+00:00
-- url     : https://prove2.me/theorems/f15374d4-6273-5997-8015-369309379bb8
-- title:
--   NDG: eq zero of tests
-- statement:
--   The NDG construction uses the eq zero of tests property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGBetaInfAbs.lean#L148-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGBetaInfAbs.lean#L148-L188

import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Definitions.hex_85.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt.B
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.eq_zero_of_tests {h : ℝ × ℝ → ℂ} (hc : ContinuousOn h Quad)
    (h0 : ∀ w₁ w₂ : ℝ → ℝ, IsTest w₁ → IsTest w₂ → ∫ τ : ℝ × ℝ, ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * h τ = 0) :
    h (1, 1) = 0 := by sorry
