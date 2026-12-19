-- Prove2me | Theorems.hex_f4.hex_c8.Thm_GlobalTheory_TopVal_TwSet_data_of_bWit
-- name    : GlobalTheory.TopVal.TwSet.data_of_bWit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:58:04.018399+00:00
-- url     : https://prove2.me/theorems/f4c8b3b7-2b8a-5464-a1bb-c8b34037d2e8
-- title:
--   Tw Set: data of b Wit
-- statement:
--   The Tw Set construction uses the data of b Wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemLevelIffTwistedClass.lean#L171-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemLevelIffTwistedClass.lean#L171-L197

import Mathlib
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColsStdOfBWit
import Definitions.hex_e8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelTrueOfWitness
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_a4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelReadingRationalAtTwistExtendsIntegralUnitarStatement
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedTupleReadingLevelCharacterStatement
import Definitions.hex_5b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffTwistedClass
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopVal GlobalTheory.TopVal.TwSet
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000

theorem GlobalTheory.TopVal.TwSet.data_of_bWit {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Bl.Prm hL} {K : Ctx} (q : Bl.WPt p.s K) {c : ℝ}
    (b : Bundle (q.w.D q.Z) q.O c) (hw : Bl.BWit q b) :
    (pk (packB b)).βX = 1 ∧ (∀ t, (pk (packB b)).Q t = q.w.I.Q ((packB b).P.I.tup t)) ∧
      ∀ g, g ∈ (lvP (packB b)).H ↔ ∀ PP (h : PP ∈ (q.B.primes q.w.px).vGs) (h' : PP ∈ (pk (packB b)).Pg),
        g ⟨PP, h'⟩ ∈ (GlobalTheory.Mem.Col2.TC.Ps q.w.I ⟨PP, h⟩).H := by sorry
