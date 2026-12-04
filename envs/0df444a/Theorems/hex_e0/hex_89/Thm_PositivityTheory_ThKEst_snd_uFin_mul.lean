-- Prove2me | Theorems.hex_e0.hex_89.Thm_PositivityTheory_ThKEst_snd_uFin_mul
-- name    : PositivityTheory.ThKEst.snd_uFin_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:13:36.167977+00:00
-- url     : https://prove2.me/theorems/e0895af6-a08e-57d4-9e09-c0ca0287603c
-- title:
--   Th KEst: snd u Fin mul
-- statement:
--   The Th KEst construction uses the snd u Fin mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/UFinMulRId.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/UFinMulRId.lean#L55-L57

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_9c.hex_f4.Def_Development_WeilBound_ThetaLifts_FrameEstimates_UFinMulRId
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

theorem PositivityTheory.ThKEst.snd_uFin_mul (a : AF F) : sndA F (uFin F * a) = sndA F a := by sorry
