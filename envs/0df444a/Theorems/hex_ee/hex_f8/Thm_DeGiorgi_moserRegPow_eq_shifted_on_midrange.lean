-- Prove2me | Theorems.hex_ee.hex_f8.Thm_DeGiorgi_moserRegPow_eq_shifted_on_midrange
-- name    : DeGiorgi.moserRegPow_eq_shifted_on_midrange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:05.89007+00:00
-- url     : https://prove2.me/theorems/eef8eb09-d333-59db-8611-3c9aef22d265
-- title:
--   De Giorgi: moser Reg Pow eq shifted on midrange
-- statement:
--   The De Giorgi construction uses the moser Reg Pow eq shifted on midrange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L146-L149
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L146-L149

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegPow_eq_shifted_on_midrange
    {ε N p t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) (htN : t ≤ N) :
    moserRegPow ε N p t = (ε + t) ^ (p / 2) - ε ^ (p / 2) := by sorry
