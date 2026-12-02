-- Prove2me | Theorems.hex_fa.hex_37.Thm_DeGiorgi_moserRegTestCutoff_tsupport_subset
-- name    : DeGiorgi.moserRegTestCutoff_tsupport_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:17.782406+00:00
-- url     : https://prove2.me/theorems/fa37dbdf-e498-51a6-99bf-c249211e3382
-- title:
--   De Giorgi: moser Reg Test Cutoff tsupport subset
-- statement:
--   The regularized Moser test function has tsupport ⊆ tsupport η ⊆ ball.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean#L133-L139
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean#L133-L139

import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserRegTestCutoff_tsupport_subset
    {u η : E → ℝ} {ε N p s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (moserRegTestCutoff η u ε N p) ⊆ Metric.ball (0 : E) s := by sorry
