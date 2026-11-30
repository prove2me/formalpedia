-- Prove2me | Theorems.hex_e5.hex_31.Thm_UpperTheory_V_Z_IntegralApplyAeEq_grow
-- name    : UpperTheory.V.Z.IntegralApplyAeEq.grow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:20:55.508973+00:00
-- url     : https://prove2.me/theorems/e531cc8d-f016-50d4-96b9-237b0b5f50be
-- title:
--   Integral Apply Ae Eq: grow
-- statement:
--   The Integral Apply Ae Eq construction uses the grow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/Grow.lean#L30-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/Grow.lean#L30-L70

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_78.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_SvSpec
import Definitions.hex_3f.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_Grow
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

theorem UpperTheory.V.Z.IntegralApplyAeEq.grow :
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W], ∃ g : ℝ → ℝ, Tendsto g atTop atTop ∧ (∀ (e : V) (t : ℝ), ‖∫ s in (0 : ℝ)..t, sh V s (one V e)‖ = g t * ‖e‖) ∧
      ∀ (f : W) (t : ℝ), ‖∫ s in (0 : ℝ)..t, sh W (-s) (one W f)‖ = g t * ‖f‖ := by sorry
