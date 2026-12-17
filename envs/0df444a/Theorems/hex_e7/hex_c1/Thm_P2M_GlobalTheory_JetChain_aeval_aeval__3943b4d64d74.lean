-- Prove2me | Theorems.hex_e7.hex_c1.Thm_P2M_GlobalTheory_JetChain_aeval_aeval__3943b4d64d74
-- name    : P2M_GlobalTheory_JetChain_aeval_aeval__3943b4d64d74
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:15:33.874649+00:00
-- url     : https://prove2.me/theorems/e7c1f6d1-548a-55fe-b282-bc93aa4b4fdb
-- title:
--   P2 M Global Theory Jet Chain aeval aeval  3943b4d64d74: P2 M Global Theory Jet Chain aeval aeval  3943b4d64d74
-- statement:
--   The P2 M Global Theory Jet Chain aeval aeval  3943b4d64d74 construction uses the P2 M Global Theory Jet Chain aeval aeval  3943b4d64d74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetMapFrameEqApplyQAdaptedCoordinates.lean#L201-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetMapFrameEqApplyQAdaptedCoordinates.lean#L201-L204

import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_98.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetMapFrameEqApplyQAdaptedCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.JetChain

theorem P2M_GlobalTheory_JetChain_aeval_aeval__3943b4d64d74 {R σ τ υ : Type} [CommSemiring R] (f : σ → MvPolynomial τ R) (g : τ → MvPolynomial υ R)
    (P : MvPolynomial σ R) :
    MvPolynomial.aeval g (MvPolynomial.aeval f P) = MvPolynomial.aeval (fun i => MvPolynomial.aeval g (f i)) P := by sorry

alias «GlobalTheory».«JetChain».«aeval_aeval'» := P2M_GlobalTheory_JetChain_aeval_aeval__3943b4d64d74
