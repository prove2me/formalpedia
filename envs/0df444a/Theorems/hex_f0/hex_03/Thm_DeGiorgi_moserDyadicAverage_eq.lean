-- Prove2me | Theorems.hex_f0.hex_03.Thm_DeGiorgi_moserDyadicAverage_eq
-- name    : DeGiorgi.moserDyadicAverage_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:02:17.488306+00:00
-- url     : https://prove2.me/theorems/f0039c3d-9db5-5e83-80e1-831471c19263
-- title:
--   De Giorgi: moser Dyadic Average eq
-- statement:
--   The De Giorgi construction uses the moser Dyadic Average eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L53-L57
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L53-L57

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]

theorem DeGiorgi.moserDyadicAverage_eq
    (u : E → ℝ) (x : E) (n : ℕ) :
    dyadicBallAverage u x (1 / 4 : ℝ) n =
      ⨍ z in Metric.ball x (moserDyadicRadius n), u z ∂volume := by sorry
