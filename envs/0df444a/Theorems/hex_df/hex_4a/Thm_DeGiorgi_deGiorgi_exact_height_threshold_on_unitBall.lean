-- Prove2me | Theorems.hex_df.hex_4a.Thm_DeGiorgi_deGiorgi_exact_height_threshold_on_unitBall
-- name    : DeGiorgi.deGiorgi_exact_height_threshold_on_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:22.193125+00:00
-- url     : https://prove2.me/theorems/df4ad570-9717-55fa-b8b1-026ed8486073
-- title:
--   De Giorgi: de Giorgi exact height threshold on unit Ball
-- statement:
--   Positive-energy height threshold on the unit ball with the exact
--   De Giorgi smallness constant.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L306-L315
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L306-L315

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.deGiorgi_exact_height_threshold_on_unitBall
    {u : E → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hI₀_pos :
      0 < ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) :
    0 < C_DeGiorgiSmallness d K *
      Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by sorry
