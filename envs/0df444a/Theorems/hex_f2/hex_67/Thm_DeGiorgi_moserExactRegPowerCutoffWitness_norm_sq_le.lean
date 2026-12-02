-- Prove2me | Theorems.hex_f2.hex_67.Thm_DeGiorgi_moserExactRegPowerCutoffWitness_norm_sq_le
-- name    : DeGiorgi.moserExactRegPowerCutoffWitness_norm_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:41.27755+00:00
-- url     : https://prove2.me/theorems/f2679fa1-aa88-513f-85d2-34dc9242dc77
-- title:
--   De Giorgi: moser Exact Reg Power Cutoff Witness norm sq le
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Power Cutoff Witness norm sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L376-L443
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L376-L443

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPowerCutoffWitness_norm_sq_le
    {u η : E → ℝ} {ε N p Cη : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (x : E) :
    ‖(moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
      (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound).weakGrad x‖ ^ 2 ≤
      2 * (η x ^ 2 * (deriv (moserExactRegPow ε N p) (max (u x) 0)) ^ 2 *
        ‖(moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x‖ ^ 2) +
      2 * (‖fderiv ℝ η x‖ ^ 2 *
        (moserExactRegPow ε N p (max (u x) 0)) ^ 2) := by sorry
