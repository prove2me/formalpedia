-- Prove2me | Theorems.hex_f6.hex_3e.Thm_UpperTheory_exists_level_indicator_unipotent_invariant
-- name    : UpperTheory.exists_level_indicator_unipotent_invariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T03:02:58.478628+00:00
-- url     : https://prove2.me/theorems/f63e4157-bd76-5bc3-98dc-a9080589de55
-- title:
--   Upper Theory: exists level indicator unipotent invariant
-- statement:
--   The Upper Theory construction uses the exists level indicator unipotent invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsLevelIndicatorUnipotentInvariant.lean#L97-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsLevelIndicatorUnipotentInvariant.lean#L97-L164

import Definitions.hex_62.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_LAbove
import Definitions.hex_46.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BlkInvVal
import Definitions.hex_b3.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriBlocks_IwahoriCentralBorel_LevLaws
import Definitions.hex_f6.hex_65.Def_Development_WeilBound_CuspidalAdmissibility_FixLev
import Definitions.hex_ca.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLevelIndicatorUnipotentInvariant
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

theorem UpperTheory.exists_level_indicator_unipotent_invariant :
    ∀ {K : Type} [Field K] [NumberField K] (S : Finset (Pl K)) (U₁ U₂ : ∀ w : Pl K, Subgroup (Gw 2 w)), Lev U₁ → Lev U₂ → ∃ (U : ∀ w : Pl K, Subgroup (Gw (2 + 2) w)) (χ : AdelicGLn.integralFiniteGL K (2 + 2) → ℂ), Lev U ∧ Continuous χ ∧ (∀ h, χ h = 0 ∨ χ h = 1) ∧ χ 1 = 1 ∧ (∀ (h₀ h : AdelicGLn.integralFiniteGL K (2 + 2)) X, fin1 (h₀ : FA K (2 + 2)) = nn X → χ (h₀ * h) = χ h) ∧ (∀ h u : AdelicGLn.integralFiniteGL K (2 + 2), (u : FA K (2 + 2)) ∈ levOn S U → χ (h * u) = χ h) ∧ ∀ (d₁ d₂ : AdelicGLn.integralFiniteGL K 2) (h : AdelicGLn.integralFiniteGL K (2 + 2)), fin1 (h : FA K (2 + 2)) = lv (fin1 (d₁ : FA K 2)) (fin1 (d₂ : FA K 2)) 0 → χ h ≠ 0 → (d₁ : FA K 2) ∈ levOn S U₁ ∧ (d₂ : FA K 2) ∈ levOn S U₂ := by sorry
