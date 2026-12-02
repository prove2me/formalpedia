-- Prove2me | Theorems.hex_db.hex_f1.Thm_DeGiorgi_superExactFwd_shiftPow_integrableOn_ball
-- name    : DeGiorgi.superExactFwd_shiftPow_integrableOn_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:23.117604+00:00
-- url     : https://prove2.me/theorems/dbf15953-23e6-5187-a523-48ad8bb83ea3
-- title:
--   De Giorgi: super Exact Fwd shift Pow integrable On ball
-- statement:
--   The De Giorgi construction uses the super Exact Fwd shift Pow integrable On ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1420-L1451
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1420-L1451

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

theorem DeGiorgi.superExactFwd_shiftPow_integrableOn_ball
    {u : E → ℝ} {ε p s : ℝ}
    (hε : 0 < ε) (hp : 0 < p) (hp1 : p < 1) (_hs : 0 < s)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) s, 0 < u x)
    (hu : MemW1pWitness 2 u (Metric.ball (0 : E) s))
    (hpInt : IntegrableOn (fun x => |u x| ^ p) (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => superExactShiftPow ε p (u x))
      (Metric.ball (0 : E) s) volume := by sorry
