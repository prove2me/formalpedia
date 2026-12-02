-- Prove2me | Theorems.hex_fd.hex_d1.Thm_DeGiorgi_moserRegPowerCutoffWitness_norm_sq_le
-- name    : DeGiorgi.moserRegPowerCutoffWitness_norm_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:48:08.381517+00:00
-- url     : https://prove2.me/theorems/fdd11392-f243-5983-9f81-2f365afab336
-- title:
--   De Giorgi: moser Reg Power Cutoff Witness norm sq le
-- statement:
--   Pointwise gradient norm bound for the regularized powered cutoff.
--   Extracted as a standalone lemma to keep the surrounding proof context small.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L30-L111
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean#L30-L111

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 800000

theorem DeGiorgi.moserRegPowerCutoffWitness_norm_sq_le
    {u η : E → ℝ} {s ε N p Cη : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (x : E) :
    ‖(moserRegPowerCutoffWitness (d := d) (p := p)
      hs hs1 hε hN hu1 hη hη_bound hη_grad_bound).weakGrad x‖ ^ 2 ≤
      2 * (η x ^ 2 * (deriv (moserRegPow ε N p) (min (max (u x) 0) N)) ^ 2 *
        ‖(moserClippedPosPartWitness (d := d) (u := u) hs hs1 hN hu1).weakGrad x‖ ^ 2) +
      2 * (‖fderiv ℝ η x‖ ^ 2 *
        (moserRegPow ε N p (min (max (u x) 0) N)) ^ 2) := by sorry
