-- Prove2me | Theorems.hex_ee.hex_f1.Thm_GlobalTheory_BigTop_Fun_LeafMMTie_leafMM_of_test
-- name    : GlobalTheory.BigTop.Fun.LeafMMTie.leafMM_of_test
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:16:08.930124+00:00
-- url     : https://prove2.me/theorems/eef1f97e-e7e0-55ea-a12b-364fdcaacc56
-- title:
--   Leaf MMTie: leaf MM of test
-- statement:
--   The Leaf MMTie construction uses the leaf MM of test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicityAtFittedPoints.lean#L94-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicityAtFittedPoints.lean#L94-L138

import Mathlib
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_cd.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotLeafMMZero
import Definitions.hex_84.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlopeEHolds
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_54.hex_8a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_TreeLeafParameterArithmeticOfBounds
import Definitions.hex_30.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PtFieldMain
import Definitions.hex_bc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityAtFittedPoints
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.LeafMMTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}

theorem GlobalTheory.BigTop.Fun.LeafMMTie.leafMM_of_test {p : PtAt ex Csz} {CF : ℝ} (d : FunIn p CF) (a : SlopeTestRemainingChoices p d.G d.W d.n) (h : TieTest d a) {C : ℝ}
    (hC : 1 ≤ C) : Formalism.L2.Indef.Tree.LeafMM d.O C := by sorry
