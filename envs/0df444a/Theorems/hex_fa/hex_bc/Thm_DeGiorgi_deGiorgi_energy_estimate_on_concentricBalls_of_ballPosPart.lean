-- Prove2me | Theorems.hex_fa.hex_bc.Thm_DeGiorgi_deGiorgi_energy_estimate_on_concentricBalls_of_ballPosPart
-- name    : DeGiorgi.deGiorgi_energy_estimate_on_concentricBalls_of_ballPosPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:37.854135+00:00
-- url     : https://prove2.me/theorems/fabc8156-081b-5bb8-a819-62c172b46936
-- title:
--   De Giorgi: de Giorgi energy estimate on concentric Balls of ball Pos Part
-- statement:
--   Localized De Giorgi energy estimate on concentric balls. This packages the
--   weighted Caccioppoli inequality together with the localization step.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L718-L833
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L718-L833

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.deGiorgi_energy_estimate_on_concentricBalls_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {r s Cη k : ℝ}
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hr : 0 < r) (hrs : r < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ r, ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A * Cη ^ 2 *
        ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by sorry
