-- Prove2me | Theorems.hex_e3.hex_88.Thm_P2M_PositivityTheory_ThKEst_sqSo_of__0db2c2d7d597
-- name    : P2M_PositivityTheory_ThKEst_sqSo_of__0db2c2d7d597
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:03.91412+00:00
-- url     : https://prove2.me/theorems/e3881f07-4629-5882-a45b-1f3e5a7c5c06
-- title:
--   P2 M Positivity Theory Th KEst sq So of  0db2c2d7d597: P2 M Positivity Theory Th KEst sq So of  0db2c2d7d597
-- statement:
--   The P2 M Positivity Theory Th KEst sq So of  0db2c2d7d597 construction uses the P2 M Positivity Theory Th KEst sq So of  0db2c2d7d597 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ThetaSumNeg.lean#L136-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ThetaSumNeg.lean#L136-L167

import Definitions.hex_d0.hex_df.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SqAllC
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_19.hex_cb.Def_Development_WeilBound_ThetaLifts_FrameEstimates_RankIffRight
import Definitions.hex_7a.hex_38.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThetaSumNeg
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

theorem P2M_PositivityTheory_ThKEst_sqSo_of__0db2c2d7d597 (hF : SoFin) (hC : SoCut) (hP : Parity) (hS : CoefSum) (hE : CoefEq) (hB : CoefBd) : SqSo := by sorry

alias «PositivityTheory».«ThKEst».«sqSo_of'» := P2M_PositivityTheory_ThKEst_sqSo_of__0db2c2d7d597
