-- Prove2me | Theorems.hex_dd.hex_82.Thm_DeGiorgi_essInf_const_sub_add_ballMeasure
-- name    : DeGiorgi.essInf_const_sub_add_ballMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:58:41.308251+00:00
-- url     : https://prove2.me/theorems/dd820e33-c7c1-54b0-9829-54fe2e2d177b
-- title:
--   De Giorgi: ess Inf const sub add ball Measure
-- statement:
--   The De Giorgi construction uses the ess Inf const sub add ball Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L450-L478
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L450-L478

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]

theorem DeGiorgi.essInf_const_sub_add_ballMeasure
    {u : E → ℝ} {c : E} {r M δ : ℝ}
    (hμ : ballMeasure c r ≠ 0)
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) u)
    (hneg_bdd_below :
      Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) (fun z => -u z))
    (hneg_bdd_above :
      Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) (fun z => -u z)) :
    essInf (fun z => M - u z + δ) (ballMeasure c r) =
      M - essSup u (ballMeasure c r) + δ := by sorry
