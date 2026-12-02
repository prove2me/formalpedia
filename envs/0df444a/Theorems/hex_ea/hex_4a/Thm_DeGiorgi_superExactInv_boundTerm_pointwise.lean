-- Prove2me | Theorems.hex_ea.hex_4a.Thm_DeGiorgi_superExactInv_boundTerm_pointwise
-- name    : DeGiorgi.superExactInv_boundTerm_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:07:52.424862+00:00
-- url     : https://prove2.me/theorems/ea4a4bc9-4e8a-5aae-9e37-0e5d54390265
-- title:
--   De Giorgi: super Exact Inv bound Term pointwise
-- statement:
--   The De Giorgi construction uses the super Exact Inv bound Term pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1593-L1615
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1593-L1615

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

theorem DeGiorgi.superExactInv_boundTerm_pointwise
    {u η : E → ℝ} {ε p Cη : ℝ} {x : E}
    (hε : 0 < ε) (hp : 0 < p)
    (hCη_nonneg : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hux : 0 < u x) :
    ‖fderiv ℝ η x‖ ^ 2 *
        (|superExactShiftPow ε (-(1 + p)) (u x)| ^ 2 /
          (-(deriv (superExactShiftReg ε (-(1 + p))) (u x)))) ≤
      Cη ^ 2 * (superExactShiftPow ε (-p) (u x) / (1 + p)) := by sorry
