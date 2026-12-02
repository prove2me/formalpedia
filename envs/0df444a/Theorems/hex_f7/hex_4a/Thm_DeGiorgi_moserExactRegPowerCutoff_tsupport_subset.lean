-- Prove2me | Theorems.hex_f7.hex_4a.Thm_DeGiorgi_moserExactRegPowerCutoff_tsupport_subset
-- name    : DeGiorgi.moserExactRegPowerCutoff_tsupport_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:19.621924+00:00
-- url     : https://prove2.me/theorems/f74afceb-6180-500e-819d-bf8130f86079
-- title:
--   De Giorgi: moser Exact Reg Power Cutoff tsupport subset
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Power Cutoff tsupport subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L267-L272
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L267-L272

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserExactRegPowerCutoff_tsupport_subset
    {u η : E → ℝ} {ε N p : ℝ}
    (hη_sub : tsupport η ⊆ Metric.ball (0 : E) 1) :
    tsupport (moserExactRegPowerCutoff η u ε N p) ⊆ Metric.ball (0 : E) 1 := by sorry
