-- Prove2me | Theorems.hex_fe.hex_61.Thm_GlobalTheory_SmallBallProd_vol_level
-- name    : GlobalTheory.SmallBallProd.vol_level
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:21:05.173829+00:00
-- url     : https://prove2.me/theorems/fe61f2af-ba98-5019-9683-d553c01074a5
-- title:
--   Small Ball Prod: vol level
-- statement:
--   The Small Ball Prod construction uses the vol level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L145-L151

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_52.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptotics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.SmallBallProd

theorem GlobalTheory.SmallBallProd.vol_level (d : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | Real.sqrt (‖y‖ ^ 2) ≤ s}
      = ENNReal.ofReal (s ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by sorry
