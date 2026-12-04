-- Prove2me | Theorems.hex_ff.hex_6c.Thm_GlobalTheory_CompanionTheory_LeviTensor_evMap_equivariant
-- name    : GlobalTheory.CompanionTheory.LeviTensor.evMap_equivariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:07:33.291153+00:00
-- url     : https://prove2.me/theorems/ff6c6499-5579-5649-aeb9-e8e303223a5d
-- title:
--   Levi Tensor: ev Map equivariant
-- statement:
--   The Levi Tensor construction uses the ev Map equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIrreducibleTensorDecomposition.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIrreducibleTensorDecomposition.lean#L93-L102

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChain
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivProdChosenIrrGLPairDegreeZero
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_e7.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfFiniteLengthSubquotients
import Definitions.hex_be.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalOfSmIndFixed
import Definitions.hex_67.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrreducibleOfFixed
import Definitions.hex_bd.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfSumApplyEqZero
import Definitions.hex_4a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviTensor
variable {G H V X : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]

theorem GlobalTheory.CompanionTheory.LeviTensor.evMap_equivariant (ρ : Representation ℂ (G × H) V) (σ : Representation ℂ G X) (p : G × H)
    (x : X ⊗[ℂ] homSp ρ σ) :
    evMap ρ σ (extTensor σ (homRep ρ σ) p x) = ρ p (evMap ρ σ x) := by sorry
