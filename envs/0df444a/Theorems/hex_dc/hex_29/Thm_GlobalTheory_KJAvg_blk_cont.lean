-- Prove2me | Theorems.hex_dc.hex_29.Thm_GlobalTheory_KJAvg_blk_cont
-- name    : GlobalTheory.KJAvg.blk_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T22:39:48.109904+00:00
-- url     : https://prove2.me/theorems/dc29a4d4-f89b-590a-a57f-20ed61e91b1d
-- title:
--   KJAvg: blk cont
-- statement:
--   The KJAvg construction uses the blk cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryAverageTranslateEqSmulBranchingMap.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryAverageTranslateEqSmulBranchingMap.lean#L36-L38

import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BrEqv
import Definitions.hex_86.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BranchingMultiplicityOneUnitaryFamiliesStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneousStatement
import Definitions.hex_77.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAverageTranslateEqSmulBranchingMap
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_d7.hex_69.Thm_Formalism_FourierDecayAlt_P_B2x2_blk_cont
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_e7.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_blk_cont
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.KJAvg
open GlobalTheory.BranchFormula

theorem GlobalTheory.KJAvg.blk_cont {n : ℕ} : Continuous (blk (n := n)) := by sorry
