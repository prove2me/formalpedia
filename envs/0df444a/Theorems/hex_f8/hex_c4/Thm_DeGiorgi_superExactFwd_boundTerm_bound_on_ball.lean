-- Prove2me | Theorems.hex_f8.hex_c4.Thm_DeGiorgi_superExactFwd_boundTerm_bound_on_ball
-- name    : DeGiorgi.superExactFwd_boundTerm_bound_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:09:59.023124+00:00
-- url     : https://prove2.me/theorems/f8c4e418-e235-52d7-88b9-b30ca4aa04de
-- title:
--   De Giorgi: super Exact Fwd bound Term bound on ball
-- statement:
--   The De Giorgi construction uses the super Exact Fwd bound Term bound on ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1741-L1854
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1741-L1854

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]

theorem DeGiorgi.superExactFwd_boundTerm_bound_on_ball
    {u η : E → ℝ} {ε p s Cη : ℝ}
    (hε : 0 < ε) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) s, 0 < u x)
    (hu : MemW1pWitness 2 u (Metric.ball (0 : E) s))
    (hpInt : IntegrableOn (fun x => |u x| ^ p) (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hCη_nonneg : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    ∫ x in Metric.ball (0 : E) s,
        ‖fderiv ℝ η x‖ ^ 2 *
          (|superExactShiftPow ε (p - 1) (u x)| ^ 2 /
            (-(deriv (superExactShiftReg ε (p - 1)) (u x)))) ∂volume ≤
      (Cη ^ 2 / (1 - p)) * ∫ x in Metric.ball (0 : E) s,
        superExactShiftPow ε p (u x) ∂volume := by sorry
