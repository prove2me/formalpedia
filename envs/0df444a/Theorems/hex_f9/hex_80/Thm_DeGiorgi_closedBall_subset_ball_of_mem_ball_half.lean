-- Prove2me | Theorems.hex_f9.hex_80.Thm_DeGiorgi_closedBall_subset_ball_of_mem_ball_half
-- name    : DeGiorgi.closedBall_subset_ball_of_mem_ball_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:21.787373+00:00
-- url     : https://prove2.me/theorems/f9808285-20bd-5082-ac6e-6bfec0a487af
-- title:
--   De Giorgi: closed Ball subset ball of mem ball half
-- statement:
--   The De Giorgi construction uses the closed Ball subset ball of mem ball half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L166-L177
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L166-L177

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.closedBall_subset_ball_of_mem_ball_half
    {x₀ x : E} {R r : ℝ}
    (hx : x ∈ Metric.ball x₀ (R / 2)) (_hr : 0 ≤ r) (hrR : r ≤ R / 2) :
    Metric.closedBall x r ⊆ Metric.ball x₀ R := by sorry
