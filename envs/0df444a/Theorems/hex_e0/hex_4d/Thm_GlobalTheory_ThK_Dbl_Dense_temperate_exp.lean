-- Prove2me | Theorems.hex_e0.hex_4d.Thm_GlobalTheory_ThK_Dbl_Dense_temperate_exp
-- name    : GlobalTheory.ThK.Dbl.Dense.temperate_exp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:41:20.938016+00:00
-- url     : https://prove2.me/theorems/e04d0142-2bbb-57d0-80e0-f77c271f1f0c
-- title:
--   Dense: temperate exp
-- statement:
--   The Dense construction uses the temperate exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RealInvL.lean#L68-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RealInvL.lean#L68-L83

import Mathlib
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_c0.hex_36.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInvL
import Theorems.hex_41.hex_57.Thm_GlobalTheory_CompanionTheory_OM_SchDiff_temperate_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal ENNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Complex

theorem GlobalTheory.ThK.Dbl.Dense.temperate_exp : Function.HasTemperateGrowth (fun t : ℝ => cexp (I * t)) := by sorry
