-- Prove2me | Theorems.hex_f3.hex_7e.Thm_GlobalTheory_TopDict_cj_apply
-- name    : GlobalTheory.TopDict.cj_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:50:06.876239+00:00
-- url     : https://prove2.me/theorems/f37e5ac0-38fa-5026-afbb-60dda51dcc2b
-- title:
--   Top Dict: cj apply
-- statement:
--   The Top Dict construction uses the cj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridFramesDoublingPolynomialExists.lean#L66-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridFramesDoublingPolynomialExists.lean#L66-L66

import Mathlib
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RegConst
import Definitions.hex_17.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FstIsFinFFrames
import Definitions.hex_87.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinFSndFrames
import Definitions.hex_dc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorMaximalCompactMovedBases
import Definitions.hex_25.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFramesDoublingPolynomialExists
import Theorems.hex_dd.hex_20.Thm_Formalism_FourierDecayAlt_P_Cx2_cj_apply
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a0.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_apply
import Theorems.hex_7b.hex_a8.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_apply
import Theorems.hex_1b.hex_a3.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_cj_apply
import Theorems.hex_ad.hex_55.Thm_Formalism_MainNotions_J_cj_apply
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.ConstRatio (Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.TopDict
open Matrix

theorem GlobalTheory.TopDict.cj_apply (e : Bool) (w : ℂ) : cj e w = if e then w else starRingEnd ℂ w := by sorry
