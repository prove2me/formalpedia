-- Prove2me | Theorems.hex_e5.hex_6a.Thm_GlobalTheory_BotPairSmall_LastRows_unitBlock_mul_int
-- name    : GlobalTheory.BotPairSmall.LastRows.unitBlock_mul_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:16.433053+00:00
-- url     : https://prove2.me/theorems/e56ab92c-7c24-53d5-bfae-b9fb840083ee
-- title:
--   Last Rows: unit Block mul int
-- statement:
--   The Last Rows construction uses the unit Block mul int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateModulusStandardThetaPresentation.lean#L107-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateModulusStandardThetaPresentation.lean#L107-L117

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorIntegralPointVacuumRootOfUnitySmul
import Definitions.hex_4b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIntegralPointSkewLatticeUnitVectorSameEigenStatement
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionCosetVectorEqTranslateUnitVector
import Definitions.hex_3c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeTranslateUnitVectorVacuumExpansioStatement
import Definitions.hex_e1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexStandardInfSkewThetaLatticeEqAbsNormPowStatement
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewIdealLatticePointRationalNormKillsStatement
import Definitions.hex_8e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAddCharThetaCommutatorPhaseSkewLatticeStatement
import Definitions.hex_d5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCongruentOfCommutatorPhaseEqStatement
import Definitions.hex_17.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardPrincipalCongruenceTransversalLeAbsNormPowStatement
import Definitions.hex_c3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNormSqLeOfRootOfUnityAddCharCombinationStatement
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModulusStandardThetaPresentation
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_FunObj_StdDatum_LiftCoset_unitBlock_mul_int
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory GlobalTheory.BotPairSmall GlobalTheory.BotPairSmall.LastRows

theorem GlobalTheory.BotPairSmall.LastRows.unitBlock_mul_int (D : D7) (o : ℕ) {a d : ℕ} (r : GA D a) (hr : r ∈ intG D a) (i : Fin d) (j : Fin a) :
    ((unitBlock D o a d).map (inc D) * (((r⁻¹ : GA D a) : GL (Fin a) (AE D)) : Matrix (Fin a) (Fin a) (AE D))) i j ∈
      OhE D := by sorry
