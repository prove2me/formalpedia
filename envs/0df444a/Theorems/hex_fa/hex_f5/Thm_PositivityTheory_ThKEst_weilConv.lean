-- Prove2me | Theorems.hex_fa.hex_f5.Thm_PositivityTheory_ThKEst_weilConv
-- name    : PositivityTheory.ThKEst.weilConv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:08:48.688681+00:00
-- url     : https://prove2.me/theorems/faf52ecb-9b2a-57e0-98d2-3fbae4b04d67
-- title:
--   Th KEst: weil Conv
-- statement:
--   The Th KEst construction uses the weil Conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/WeilConv.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/WeilConv.lean#L58-L59

import Definitions.hex_46.hex_0a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_DomWeil
import Definitions.hex_78.hex_2e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SoSemi
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_76.hex_ac.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IContOf
import Definitions.hex_ac.hex_0d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_GrpTop
import Definitions.hex_45.hex_e5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_BlockForm
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SiegelAll
import Definitions.hex_d0.hex_df.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SqAllC
import Definitions.hex_7a.hex_38.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThetaSumNeg
import Definitions.hex_cf.hex_be.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HermitianFormDetNeZero
import Definitions.hex_e3.hex_65.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IsCompactIntV
import Definitions.hex_33.hex_81.Def_Development_WeilBound_ThetaLifts_FrameEstimates_Parity
import Definitions.hex_5e.hex_5e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSum
import Definitions.hex_59.hex_a3.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefEq
import Definitions.hex_1b.hex_a6.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefBd
import Definitions.hex_c3.hex_b0.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefReal
import Definitions.hex_d6.hex_21.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInj
import Definitions.hex_d3.hex_bf.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatInv
import Definitions.hex_85.hex_45.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatMeas
import Definitions.hex_d9.hex_71.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatCpt
import Definitions.hex_f8.hex_ca.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatArch
import Definitions.hex_fa.hex_76.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatTor
import Definitions.hex_62.hex_99.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatFull
import Definitions.hex_45.hex_33.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ExistsColsDetNeZero
import Definitions.hex_67.hex_a1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_OneVar
import Definitions.hex_fb.hex_29.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FrameBasis
import Definitions.hex_e5.hex_6e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FundamentalDomainFiniteVolume
import Definitions.hex_10.hex_ef.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_TriplePairHolds
import Definitions.hex_7c.hex_a5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_WeilConv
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

theorem PositivityTheory.ThKEst.weilConv (h : GlobalTheory.Published.SiegelSetUnitary) (hB : ThetaBasic) : WeilConv := by sorry
