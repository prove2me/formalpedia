-- Prove2me | Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser
-- name    : DeGiorgi.one_le_C_Moser
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:37:05.558504+00:00
-- url     : https://prove2.me/theorems/ffe50511-fb76-5fb4-962c-b69917e15851
-- title:
--   De Giorgi: one le C Moser
-- statement:
--   The De Giorgi construction uses the one le C Moser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Constants.lean#L59-L60
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Constants.lean#L59-L60

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_2c.hex_e4.Def_DeGiorgi_DeGiorgiIteration
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.one_le_C_Moser : 1 ≤ C_Moser d := by sorry
