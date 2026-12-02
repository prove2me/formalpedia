-- Prove2me | Theorems.hex_fd.hex_a2.Thm_DeGiorgi_ball_subset_ball_of_mem_ball_half
-- name    : DeGiorgi.ball_subset_ball_of_mem_ball_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:13:09.03634+00:00
-- url     : https://prove2.me/theorems/fda2b4a0-f492-5b6f-8174-fe9007b1f0f1
-- title:
--   De Giorgi: ball subset ball of mem ball half
-- statement:
--   The De Giorgi construction uses the ball subset ball of mem ball half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L153-L164
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L153-L164

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.ball_subset_ball_of_mem_ball_half
    {x₀ x : E} {R r : ℝ}
    (hx : x ∈ Metric.ball x₀ (R / 2)) (_hr : 0 ≤ r) (hrR : r ≤ R / 2) :
    Metric.ball x r ⊆ Metric.ball x₀ R := by sorry
