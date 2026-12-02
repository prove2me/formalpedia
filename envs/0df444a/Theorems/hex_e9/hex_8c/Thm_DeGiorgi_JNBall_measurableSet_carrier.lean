-- Prove2me | Theorems.hex_e9.hex_8c.Thm_DeGiorgi_JNBall_measurableSet_carrier
-- name    : DeGiorgi.JNBall.measurableSet_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:12:00.360618+00:00
-- url     : https://prove2.me/theorems/e98c23f1-0460-5c1c-90c7-6659532837fb
-- title:
--   JNBall: measurable Set carrier
-- statement:
--   The JNBall construction uses the measurable Set carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L70-L71
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L70-L71

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.JNBall

theorem DeGiorgi.JNBall.measurableSet_carrier {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    MeasurableSet b.carrier := by sorry
