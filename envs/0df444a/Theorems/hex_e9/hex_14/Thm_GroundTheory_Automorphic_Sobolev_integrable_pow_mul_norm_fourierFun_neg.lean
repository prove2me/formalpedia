-- Prove2me | Theorems.hex_e9.hex_14.Thm_GroundTheory_Automorphic_Sobolev_integrable_pow_mul_norm_fourierFun_neg
-- name    : GroundTheory.Automorphic.Sobolev.integrable_pow_mul_norm_fourierFun_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T23:34:26.665549+00:00
-- url     : https://prove2.me/theorems/e914584a-e8cc-4a99-9b27-e92870d91b5c
-- title:
--   Sobolev: integrable pow mul norm fourier Fun neg
-- statement:
--   The Sobolev construction uses the integrable pow mul norm fourier Fun neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevEmbedding.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevEmbedding.lean#L89-L93

import Mathlib
import Definitions.hex_16.hex_48.Def_GroundTheory_AutomorphicForms_PartialDifferential_Sobolev
import Definitions.hex_7f.hex_3e.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem GroundTheory.Automorphic.Sobolev.integrable_pow_mul_norm_fourierFun_neg {s : ℝ} {j : ℕ}
    (hj : (Module.finrank ℝ E : ℝ) < 2 * (s - j)) (u : SobolevSpace E F s) :
    Integrable (fun ξ : E ↦ ‖ξ‖ ^ j * ‖fourierFun u (-ξ)‖) (volume : Measure E) := by sorry
