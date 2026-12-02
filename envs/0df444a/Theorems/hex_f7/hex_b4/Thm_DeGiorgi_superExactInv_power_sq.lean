-- Prove2me | Theorems.hex_f7.hex_b4.Thm_DeGiorgi_superExactInv_power_sq
-- name    : DeGiorgi.superExactInv_power_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:50.367931+00:00
-- url     : https://prove2.me/theorems/f7b47c6f-f807-5e97-b406-7a84b9931908
-- title:
--   De Giorgi: super Exact Inv power sq
-- statement:
--   The De Giorgi construction uses the super Exact Inv power sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1217-L1228
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1217-L1228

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

theorem DeGiorgi.superExactInv_power_sq
    {ε p t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    (superExactShiftPow ε (-(p / 2)) t) ^ 2 =
      superExactShiftPow ε (-p) t := by sorry
