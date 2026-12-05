-- Prove2me | Theorems.hex_f5.hex_c4.Thm_GlobalTheory_SiegelWeilMean_lintegral_eq_of_meanC
-- name    : GlobalTheory.SiegelWeilMean.lintegral_eq_of_meanC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:13:11.885569+00:00
-- url     : https://prove2.me/theorems/f5c42165-1f99-5428-9921-c12264805b27
-- title:
--   Siegel Weil Mean: lintegral eq of mean C
-- statement:
--   The Siegel Weil Mean construction uses the lintegral eq of mean C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelMeanOfWeilSiegel.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelMeanOfWeilSiegel.lean#L32-L44

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueInfEmb
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianTermMeasurableAndStabilizerInvariant
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsOfFixedInt
import Definitions.hex_0c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProductStatement
import Definitions.hex_7a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramifiedStatement
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquivStatement
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_90.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSelfDualLatticeCompletionMaxOrderStatement
import Definitions.hex_0a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSchwartzBruhatIndicatorLocalLatticeCompletionStatement
import Definitions.hex_8c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLattStatement
import Definitions.hex_67.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndicatorCompletedLatticeEqFinprodLocalStatement
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicLatticeClosureIffSwapMemSpanStatement
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedAdditiveCharacterConductor
import Definitions.hex_dc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanOfWeilSiegel
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Count GlobalTheory.GaussMean
open Formalism.MainNotions.S (AutInst uMat)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SiegelWeilMean

theorem GlobalTheory.SiegelWeilMean.lintegral_eq_of_meanC {α : Type} [MeasurableSpace α] (μ : Measure α) (S : Set α) (hS : μ S < ⊤)
    (G : α → ENNReal) (hG : Measurable G) (hfin : ∫⁻ a in S, G a ∂μ < ⊤) (c : ℝ)
    (h : meanC μ S (fun a => ((G a).toReal : ℂ)) = (c : ℂ)) :
    ∫⁻ a in S, G a ∂μ = μ S * ENNReal.ofReal c := by sorry
