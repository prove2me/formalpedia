-- Prove2me | Theorems.hex_ea.hex_67.Thm_DeGiorgi_superExactInv_deriv_tendsto
-- name    : DeGiorgi.superExactInv_deriv_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:12:32.65616+00:00
-- url     : https://prove2.me/theorems/ea672909-8d52-5cff-994b-5bcba4924a89
-- title:
--   De Giorgi: super Exact Inv deriv tendsto
-- statement:
--   The De Giorgi construction uses the super Exact Inv deriv tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L212-L228
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L212-L228

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
omit [NeZero d]

theorem DeGiorgi.superExactInv_deriv_tendsto
    {u : E → ℝ} {p : ℝ} {x : E}
    (hux : 0 < u x) :
    Filter.Tendsto
      (fun n : ℕ => deriv (superExactShiftReg (superEpsSeq n) (-(p / 2))) (u x))
      Filter.atTop
      (nhds ((-(p / 2)) * |(u x)⁻¹| ^ (p / 2 + 1))) := by sorry
