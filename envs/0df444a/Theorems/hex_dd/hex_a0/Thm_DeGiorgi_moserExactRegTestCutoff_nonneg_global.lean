-- Prove2me | Theorems.hex_dd.hex_a0.Thm_DeGiorgi_moserExactRegTestCutoff_nonneg_global
-- name    : DeGiorgi.moserExactRegTestCutoff_nonneg_global
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:04.899195+00:00
-- url     : https://prove2.me/theorems/dda0f364-2ea8-5d2e-a4c1-4b9727c00ec8
-- title:
--   De Giorgi: moser Exact Reg Test Cutoff nonneg global
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Cutoff nonneg global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L236-L252
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L236-L252

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserExactRegTestCutoff_nonneg_global
    {u η : E → ℝ} {ε N p : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N) (hp : 1 < p)
    (_hη_nonneg : ∀ x, 0 ≤ η x) :
    ∀ x, 0 ≤ moserExactRegTestCutoff η u ε N p x := by sorry
