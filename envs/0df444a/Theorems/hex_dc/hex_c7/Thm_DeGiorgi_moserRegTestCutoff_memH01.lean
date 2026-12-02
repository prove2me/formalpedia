-- Prove2me | Theorems.hex_dc.hex_c7.Thm_DeGiorgi_moserRegTestCutoff_memH01
-- name    : DeGiorgi.moserRegTestCutoff_memH01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:45:47.338285+00:00
-- url     : https://prove2.me/theorems/dcc7d3ef-398b-57bd-84cc-0e71e3792bd6
-- title:
--   De Giorgi: moser Reg Test Cutoff mem H01
-- statement:
--   The regularized Moser test function belongs to `H₀¹(B_s)`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean#L142-L160
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean#L142-L160

import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegTestCutoff_memH01
    {u η : E → ℝ} {s ε N p Cη : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) (hN : 0 ≤ N) (_hp : 1 < p)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    MemH01 (moserRegTestCutoff η u ε N p) (Metric.ball (0 : E) s) := by sorry
