-- Prove2me | Theorems.hex_fe.hex_c5.Thm_PositivityTheory_ThKCT_ctFub_of
-- name    : PositivityTheory.ThKCT.ctFub_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:12:44.070433+00:00
-- url     : https://prove2.me/theorems/fec5fd93-6b7b-5d50-a8ee-8158473e36b0
-- title:
--   Th KCT: ct Fub of
-- statement:
--   The Th KCT construction uses the ct Fub of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/IntegrableProdOfBound.lean#L20-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/IntegrableProdOfBound.lean#L20-L56

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_b1.hex_3f.Def_Development_WeilBound_ThetaLifts_SmallCones_IntegrableProdOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst

theorem PositivityTheory.ThKCT.ctFub_of (hU : UnipEx) (hT : ThetaBasic) (hG : GrpTop) (hE : EpsOf) : CTFub := by sorry
