-- Prove2me | Theorems.hex_dc.hex_a5.Thm_PositivityTheory_ThKF0_evZero_of_adel
-- name    : PositivityTheory.ThKF0.evZero_of_adel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:33:12.347338+00:00
-- url     : https://prove2.me/theorems/dca569e9-087b-559a-8824-c8dbe8a53e6d
-- title:
--   Th KF0: ev Zero of adel
-- statement:
--   The Th KF0 construction uses the ev Zero of adel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvAdel.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvAdel.lean#L81-L81

import Definitions.hex_39.hex_97.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ModelChangeOf
import Definitions.hex_1b.hex_ac.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MapEqOfSmul
import Definitions.hex_cb.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvAdel
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0

theorem PositivityTheory.ThKF0.evZero_of_adel (hA : PositivityTheory.Mix.AdelSt) (hDq : SchwartzDq) (h : AdaptedModelEvaluationAtZero) : EvZero := by sorry
