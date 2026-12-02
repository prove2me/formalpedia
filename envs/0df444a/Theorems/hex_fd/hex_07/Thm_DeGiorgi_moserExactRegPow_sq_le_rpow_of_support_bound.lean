-- Prove2me | Theorems.hex_fd.hex_07.Thm_DeGiorgi_moserExactRegPow_sq_le_rpow_of_support_bound
-- name    : DeGiorgi.moserExactRegPow_sq_le_rpow_of_support_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:45:04.116538+00:00
-- url     : https://prove2.me/theorems/fd07909a-46f4-5607-90a6-51b1c469feb9
-- title:
--   De Giorgi: moser Exact Reg Pow sq le rpow of support bound
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow sq le rpow of support bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L695-L705
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L695-L705

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserExactRegPow_sq_le_rpow_of_support_bound
    {ε N p : ℝ} {u : E → ℝ} {x : E}
    (hε : 0 < ε) (hp : 1 < p)
    (hbound : max (u x) 0 < N) :
    moserExactRegPow ε N p (max (u x) 0) ^ 2 ≤
      (ε + |max (u x) 0|) ^ p := by sorry
