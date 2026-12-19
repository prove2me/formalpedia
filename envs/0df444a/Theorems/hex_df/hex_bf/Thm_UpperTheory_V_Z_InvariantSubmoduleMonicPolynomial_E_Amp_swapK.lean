-- Prove2me | Theorems.hex_df.hex_bf.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_E_Amp_swapK
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.swapK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:46:36.839068+00:00
-- url     : https://prove2.me/theorems/dfbf47c8-8620-5e76-a9ff-e41db7230aaf
-- title:
--   Amp: swap K
-- statement:
--   The Amp construction uses the swap K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L21-L24

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_71.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriHeckeInjectivity_AmpGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology UpperTheory.ConvolutionTheory.L1
open scoped ComplexConjugate Pointwise
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K]
omit [Group K] [IsTopologicalGroup K]

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.swapK {A : Type} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] (α : Measure A) [IsFiniteMeasure α]
    (κ : Measure K) [IsFiniteMeasure κ] {f : A → K → ℂ} (hf : Continuous (Function.uncurry f)) :
    ∫ x, ∫ y, f x y ∂κ ∂α = ∫ y, ∫ x, f x y ∂α ∂κ := by sorry
