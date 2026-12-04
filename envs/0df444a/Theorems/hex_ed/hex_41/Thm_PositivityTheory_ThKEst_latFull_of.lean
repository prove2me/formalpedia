-- Prove2me | Theorems.hex_ed.hex_41.Thm_PositivityTheory_ThKEst_latFull_of
-- name    : PositivityTheory.ThKEst.latFull_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:43.575029+00:00
-- url     : https://prove2.me/theorems/ed415935-f027-51e2-9558-7c4c42cbc11d
-- title:
--   Th KEst: lat Full of
-- statement:
--   The Th KEst construction uses the lat Full of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LatFull.lean#L13-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LatFull.lean#L13-L47

import Definitions.hex_9f.hex_ee.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IntMvPolynomialCoeffAbsSumMulLe
import Definitions.hex_62.hex_99.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatFull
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

theorem PositivityTheory.ThKEst.latFull_of : LatTor → Minor → LatFull := by sorry
