-- Prove2me | Theorems.hex_de.hex_99.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_fderiv_int
-- name    : Formalism.FourierDecayAlt.P.SliceIntegralLemmas.fderiv_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:02:44.386852+00:00
-- url     : https://prove2.me/theorems/de994892-70e1-52f6-bbae-d6908618cd47
-- title:
--   Slice Integral Lemmas: fderiv int
-- statement:
--   The Slice Integral Lemmas construction uses the fderiv int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasFDerivAtInt.lean#L134-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasFDerivAtInt.lean#L134-L148

import Definitions.hex_20.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentiableAtOfPuncturedSmooth
import Definitions.hex_f7.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointInChart
import Definitions.hex_e2.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (ℓ : X → E →L[ℂ] E)

theorem Formalism.FourierDecayAlt.P.SliceIntegralLemmas.fderiv_int {Φ : X → V1 E} (h : Good Φ) (hℓ : Continuous ℓ) {f : V1 E} (hf : IsInt μ ℓ Φ f) {τ0 : ℂ}
    (hτ0 : τ0 ≠ 0) (w : ℂ) :
    fderiv ℝ (f : ℂ → E) τ0 w = ∫ v, ℓ v (fderiv ℝ (Φ v : ℂ → E) τ0 w) ∂μ := by sorry
