-- Prove2me | Theorems.hex_f1.hex_bb.Thm_PositivityTheory_ThKEst_Nice_lin
-- name    : PositivityTheory.ThKEst.Nice.lin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:41:11.258542+00:00
-- url     : https://prove2.me/theorems/f1bbfd5a-a9d1-5381-8c1d-4452c3b8d2d3
-- title:
--   Nice: lin
-- statement:
--   The Nice construction uses the lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/SigRapid.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/SigRapid.lean#L87-L94

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_e3.hex_65.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IsCompactIntV
import Definitions.hex_fc.hex_eb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_SigThConst
import Definitions.hex_80.hex_a1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SigRapid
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
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}

theorem PositivityTheory.ThKEst.Nice.lin (hU : UMGLin) (hc : IsCMExt F E σ) (hJ : EpsHerm σ W.J) {f f' : UA σ W.J → ℂ} (h : Nice B W f)
    (h' : Nice B W f') (a b : ℂ) : Nice B W (a • f + b • f') := by sorry
