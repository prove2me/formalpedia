-- Prove2me | Theorems.hex_e3.hex_ce.Thm_GlobalTheory_TopLevelInv_isSBHalf_halfInd
-- name    : GlobalTheory.TopLevelInv.isSBHalf_halfInd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:42:41.95298+00:00
-- url     : https://prove2.me/theorems/e3ce6754-45a1-5be8-b894-d5f14ddd5ac6
-- title:
--   Top Level Inv: is SBHalf half Ind
-- statement:
--   The Top Level Inv construction uses the is SBHalf half Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ActOOneResGCompl.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ActOOneResGCompl.lean#L80-L87

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_1c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOOneResGCompl
import Theorems.hex_85.hex_5f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_actO_actO
import Theorems.hex_59.hex_f3.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isDetAt_detAt
import Theorems.hex_98.hex_27.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isHalf_actO
import Theorems.hex_76.hex_62.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_compl
import Theorems.hex_c4.hex_f6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_mul
import Theorems.hex_05.hex_f6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_one
import Theorems.hex_b4.hex_0b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_suppAt_resG
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_WeilVacMove_isHalf_actO
import Theorems.hex_23.hex_c6.Thm_GlobalTheory_isSBHalf_halfInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
open Formalism.IndefR.Fin.LevelGroupLemmas (resG detAt resG_compl suppAt_resG isDetAt_detAt resG_one resG_mul actO_actO isHalf_actO)
noncomputable section
open GlobalTheory GlobalTheory.TopLevelInv

theorem GlobalTheory.TopLevelInv.isSBHalf_halfInd {D : D7} {m n : ℕ} (e : AE D) (Λ : AddSubgroup (Mx D m n)) : IsSBHalf e Λ (halfInd e Λ) := by sorry
