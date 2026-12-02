-- Prove2me | Theorems.hex_f6.hex_a5.Thm_DeGiorgi_ae_eq_dyadicBallAverageLimit_on_halfBall
-- name    : DeGiorgi.ae_eq_dyadicBallAverageLimit_on_halfBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:35.079192+00:00
-- url     : https://prove2.me/theorems/f6a5c4d3-ff0a-5ce6-8872-aa578ba59361
-- title:
--   De Giorgi: ae eq dyadic Ball Average Limit on half Ball
-- statement:
--   On the inner ball, the dyadic Campanato average limit agrees a.e. with the original function.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L581-L658
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L581-L658

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.ae_eq_dyadicBallAverageLimit_on_halfBall
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp) :
    ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (R / 2)),
      dyadicBallAverageLimit u x (R / 2) = u x := by sorry
