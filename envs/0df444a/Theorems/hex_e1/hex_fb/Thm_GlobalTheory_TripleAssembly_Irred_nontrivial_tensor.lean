-- Prove2me | Theorems.hex_e1.hex_fb.Thm_GlobalTheory_TripleAssembly_Irred_nontrivial_tensor
-- name    : GlobalTheory.TripleAssembly.Irred.nontrivial_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:54:28.933806+00:00
-- url     : https://prove2.me/theorems/e1fb0ac7-eb06-5df2-82a0-cad3f8f5d9df
-- title:
--   Irred: nontrivial tensor
-- statement:
--   The Irred construction uses the nontrivial tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilGlobalFactor.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilGlobalFactor.lean#L48-L68

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawFramesWeilEquivalence
import Definitions.hex_74.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilArchimedeanFactorStatement
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilUnramifiedFactorStatement
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsArchimedeanIdentityStatement
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIrreducibleOfCountableDimensionIrreducibleStatement
import Definitions.hex_e6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorProductIrreducibleCountableDimenStatement
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankSchwartzBruhatAdicCompletionPiLeAleph0Statement
import Definitions.hex_b6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelStandardCharacterStatement
import Definitions.hex_bb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParamSubgroupTransposeGramLieAt
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_e8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchimedeanCharExponentsConjOfHasInfExp
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_65.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilGlobalFactor
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleAssembly GlobalTheory.TripleAssembly.Irred

theorem GlobalTheory.TripleAssembly.Irred.nontrivial_tensor {ι : Type} {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] (s : ∀ i, N i)
    (hs : {i | s i = 0}.Finite) (hN : ∀ i, Nontrivial (N i)) (P : Type) [AddCommGroup P] [Module ℂ P] [Nontrivial P] :
    Nontrivial (TensorProduct ℂ P (GlobalTheory.SmallThetaModules.RTens s)) := by sorry
