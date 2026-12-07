-- Prove2me | Theorems.hex_e8.hex_92.Thm_GlobalTheory_Mem_SymChar_CharProd_psiK_ne_one
-- name    : GlobalTheory.Mem.SymChar.CharProd.psiK_ne_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:47:45.451965+00:00
-- url     : https://prove2.me/theorems/e892a816-e994-54c6-8bdd-6c5c0828e970
-- title:
--   Char Prod: psi K ne one
-- statement:
--   The Char Prod construction uses the psi K ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteAddCharConjEqProdPlaceResidueChars.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteAddCharConjEqProdPlaceResidueChars.lean#L54-L55

import Mathlib
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OtherInstanceCharacterEqPsiSymmetricArgument
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntTraceModEqSumResiduesSplitPrimeStatement
import Definitions.hex_a5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlacesOverTypePrimeChosenAndConjStatement
import Definitions.hex_b3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemPrimeOfInclEMemPlaceIdealIntegralAdelicSpanStatement
import Definitions.hex_a4.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerLiftModNatIntegralAdeleTensorStatement
import Definitions.hex_4b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpDivMulEqStdAddCharMulOfCoprimeStatement
import Definitions.hex_76.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarFiniteAddCharDivNatEqExpTraceStatement
import Definitions.hex_23.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAddCharConjEqProdPlaceResidueChars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymChar GlobalTheory.Mem.SymChar.CharProd
open Classical

theorem GlobalTheory.Mem.SymChar.CharProd.psiK_ne_one (D : D7) (k : Fin 2) : psiK D k ≠ 1 := by sorry
