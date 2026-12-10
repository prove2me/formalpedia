-- Prove2me | Theorems.hex_fe.hex_a4.Thm_GlobalTheory_EllTraceProof_charpoly_eq_of_isConj
-- name    : GlobalTheory.EllTraceProof.charpoly_eq_of_isConj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T06:11:26.880514+00:00
-- url     : https://prove2.me/theorems/fea42c27-30af-50bb-b6e1-6d06b11022d4
-- title:
--   Ell Trace Proof: charpoly eq of is Conj
-- statement:
--   The Ell Trace Proof construction uses the charpoly eq of is Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticTraceOfInputs.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticTraceOfInputs.lean#L53-L57

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_41.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleRationalClassKernelIntegralsStatement
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeHypothesisFormsAgreeStatement
import Definitions.hex_84.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncatedKernelOrbitSumStatement
import Definitions.hex_1f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRegularSemisimpleOfTestFunctionNeZeroStatement
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralHasSumEqIntegralIndicatorHasSumStatement
import Definitions.hex_bb.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumConjClassesRegroupWithInvariantSelectionStatement
import Definitions.hex_ab.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceOfInputs
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_RegSSClass_charpoly_eq_of_isConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EllTraceProof
open GlobalTheory.TruncKer

theorem GlobalTheory.EllTraceProof.charpoly_eq_of_isConj {D : D7} {V : HSp D} {a b : GF V} (h : IsConj a b) :
    a.1.1.charpoly = b.1.1.charpoly := by sorry
