-- Prove2me | Theorems.hex_fe.hex_18.Thm_PositivityTheory_ThKEst_domSoU_of
-- name    : PositivityTheory.ThKEst.domSoU_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:13:39.426032+00:00
-- url     : https://prove2.me/theorems/fe1890fc-cc0c-5908-bb16-5e3669f57ba6
-- title:
--   Th KEst: dom So U of
-- statement:
--   The Th KEst construction uses the dom So U of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/SoSemi.lean#L104-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/SoSemi.lean#L104-L114

import Definitions.hex_0f.hex_bf.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatSumRedH
import Definitions.hex_78.hex_2e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SoSemi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKEst.domSoU_of (hE : EpsOf) (hV : FinVolU) (hS : SoSemiU) : DomSoU := by sorry
