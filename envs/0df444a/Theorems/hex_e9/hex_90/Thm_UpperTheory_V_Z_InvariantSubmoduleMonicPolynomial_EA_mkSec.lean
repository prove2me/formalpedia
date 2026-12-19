-- Prove2me | Theorems.hex_e9.hex_90.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_EA_mkSec
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.EA.mkSec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T03:00:28.404974+00:00
-- url     : https://prove2.me/theorems/e9901c03-692a-5ebe-a587-d6350833bfb2
-- title:
--   EA: mk Sec
-- statement:
--   The EA construction uses the mk Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IntegralCompression/ContinuousEntryCharacters/UnipBlocks.lean#L312-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IntegralCompression/ContinuousEntryCharacters/UnipBlocks.lean#L312-L401

import Definitions.hex_62.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_LAbove
import Definitions.hex_e3.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_UnipBlocks
import Definitions.hex_46.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BlkInvVal
import Definitions.hex_4d.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_PkLaws
import Definitions.hex_2b.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_AdMeas
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_b5.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_ContinuousEntryCharacters_UnipBlocks
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Filter Topology Matrix
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.ArchWhittakerC UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.EA
open scoped ComplexConjugate Classical InnerProductSpace
open scoped NumberField.AdeleRing

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.EA.mkSec :
    ∀ (K : Type) [Field K] [NumberField K] (Λ : G1 K 2 → G1 K 2 → G1 K (2 + 2) → ℂ), Continuous (fun p : G1 K 2 × G1 K 2 × KG K (2 + 2) => Λ p.1 p.2.1 p.2.2) →
      (∀ m₁ m₂, ∀ u₁ ∈ KG K 2, ∀ u₂ ∈ KG K 2, ∀ k ∈ KG K (2 + 2), Λ (m₁ * u₁) (m₂ * u₂) k = Λ m₁ m₂ (lv u₁ u₂ 0 * k)) →
      (∀ m₁ m₂ X, nn X ∈ KG K (2 + 2) → ∀ k ∈ KG K (2 + 2), Λ m₁ m₂ (nn X * k) = Λ m₁ m₂ k) →
      ∃ f : G1 K (2 + 2) → ℂ, Continuous f ∧ ∀ X m₁ m₂ t, ∀ k ∈ KG K (2 + 2), f (nn X * lv m₁ m₂ t * k) = Λ m₁ m₂ k := by sorry
