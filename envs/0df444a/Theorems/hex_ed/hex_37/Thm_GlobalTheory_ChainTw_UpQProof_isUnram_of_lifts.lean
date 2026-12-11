-- Prove2me | Theorems.hex_ed.hex_37.Thm_GlobalTheory_ChainTw_UpQProof_isUnram_of_lifts
-- name    : GlobalTheory.ChainTw.UpQProof.isUnram_of_lifts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T22:17:57.871258+00:00
-- url     : https://prove2.me/theorems/ed374bec-3b23-5da1-bf19-be1c28509dbc
-- title:
--   Up QProof: is Unram of lifts
-- statement:
--   The Up QProof construction uses the is Unram of lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainThetaLiftUpLowerBlockParameterProof.lean#L64-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainThetaLiftUpLowerBlockParameterProof.lean#L64-L89

import Mathlib
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_dc.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerBlockParameterTransferInvariantPairingStatement
import Definitions.hex_9d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearModelTwistPlaceInThetaFunctionsStatement
import Definitions.hex_86.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsChartsAtTwistPlacesChain
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaIntegralConjCuspFormParameterTransfer
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainUpwardLiftHeckeParamTransferred
import Definitions.hex_49.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitProjectionUnderEqResidueCardEqAbsNorm
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TameLiftResidueCharacterIsTameNotUnramified
import Definitions.hex_28.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftsCharOfResidueCharAtSplitPlaceStatement
import Definitions.hex_08.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftChainSplittingCharactersResidueUnramifi
import Definitions.hex_70.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainThetaLiftUpLowerBlockParameterProof
import Theorems.hex_7e.hex_11.Thm_Formalism_FourierDecayAlt_P_A5x7_datum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ChainTw GlobalTheory.ChainTw.UpQProof

theorem GlobalTheory.ChainTw.UpQProof.isUnram_of_lifts {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)} (φ : SplitProj D v) (PP : Pl D.host.E) (hP : IsProjAt φ PP)
    (a : (kP PP)ˣ →* ℂˣ) (μ μ' : (Fv D.host.F v)ˣ →* ℂˣ) (h : LiftsChar φ PP μ a) (h' : LiftsChar φ PP μ' a) :
    GlobalTheory.SplitWeil.IsUnram (μ * μ'⁻¹) := by sorry
