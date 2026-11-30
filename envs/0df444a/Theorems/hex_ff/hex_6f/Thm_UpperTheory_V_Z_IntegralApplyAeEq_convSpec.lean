-- Prove2me | Theorems.hex_ff.hex_6f.Thm_UpperTheory_V_Z_IntegralApplyAeEq_convSpec
-- name    : UpperTheory.V.Z.IntegralApplyAeEq.convSpec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:55:43.21219+00:00
-- url     : https://prove2.me/theorems/ff6fc6a9-5d41-5ce9-8e87-7da3fa582e58
-- title:
--   Integral Apply Ae Eq: conv Spec
-- statement:
--   The Integral Apply Ae Eq construction uses the conv Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/ConvSpec.lean#L8-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/ConvSpec.lean#L8-L45

import Definitions.hex_83.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_AeIntegral
import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_d8.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ConvSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq Set Filter Topology UpperTheory.V.Z.IntegralApplyAeEq
open scoped InnerProductSpace FourierTransform ComplexConjugate

theorem UpperTheory.V.Z.IntegralApplyAeEq.convSpec :
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] (κ : ℝ → V →L[ℂ] W), Ker κ → ∀ u : L V, (∀ᵐ x : ℝ, conv κ u x = ∫ t : ℝ, κ t (u (x + t))) ∧
      Integrable (fun t => (κ t).compLpL 2 volume (sh V t u)) ∧ conv κ u = ∫ t, (κ t).compLpL 2 volume (sh V t u) := by sorry
