-- Prove2me | Theorems.hex_ed.hex_d6.Thm_PositivityTheory_ThKEst_fourierInj_of
-- name    : PositivityTheory.ThKEst.fourierInj_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:08.116912+00:00
-- url     : https://prove2.me/theorems/edd6ee12-e6ae-52d5-a9ab-1a40a60bf06f
-- title:
--   Th KEst: fourier Inj of
-- statement:
--   The Th KEst construction uses the fourier Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FourierInj.lean#L158-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FourierInj.lean#L158-L198

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_0f.hex_cc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInjA
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_d6.hex_21.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInj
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
open scoped NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels BoundedContinuousFunction
open FourInj

theorem PositivityTheory.ThKEst.fourierInj_of : FourierInj := by sorry
