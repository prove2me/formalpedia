-- Prove2me | Theorems.hex_f2.hex_26.Thm_DeGiorgi_moserExactRegTestPow_hasDerivAt_shifted
-- name    : DeGiorgi.moserExactRegTestPow_hasDerivAt_shifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:16.170705+00:00
-- url     : https://prove2.me/theorems/f22684f7-d765-5765-8806-5e8bf055b893
-- title:
--   De Giorgi: moser Exact Reg Test Pow has Deriv At shifted
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow has Deriv At shifted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L466-L490
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L466-L490

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_hasDerivAt_shifted
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (htN : t < N) :
    HasDerivAt (moserExactRegTestPow ε N p)
      ((p - 1) * (ε + t) ^ (p - 2)) t := by sorry
