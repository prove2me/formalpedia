-- Prove2me | Theorems.hex_fd.hex_90.Thm_DeGiorgi_moserRegPow_deriv_bounded
-- name    : DeGiorgi.moserRegPow_deriv_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:20.04229+00:00
-- url     : https://prove2.me/theorems/fd90faa4-dc3c-5289-ac8a-1bb4bd383ea7
-- title:
--   De Giorgi: moser Reg Pow deriv bounded
-- statement:
--   The De Giorgi construction uses the moser Reg Pow deriv bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L151-L179
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L151-L179

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegPow_deriv_bounded
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ∃ M, ∀ t, |deriv (moserRegPow ε N p) t| ≤ M := by sorry
