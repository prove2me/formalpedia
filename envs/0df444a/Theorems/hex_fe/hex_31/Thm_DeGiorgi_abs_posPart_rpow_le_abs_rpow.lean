-- Prove2me | Theorems.hex_fe.hex_31.Thm_DeGiorgi_abs_posPart_rpow_le_abs_rpow
-- name    : DeGiorgi.abs_posPart_rpow_le_abs_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:51:56.357328+00:00
-- url     : https://prove2.me/theorems/fe31827b-fcd0-55f4-b037-5cc743d6d6bd
-- title:
--   De Giorgi: abs pos Part rpow le abs rpow
-- statement:
--   The De Giorgi construction uses the abs pos Part rpow le abs rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L270-L277
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L270-L277

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]

theorem DeGiorgi.abs_posPart_rpow_le_abs_rpow
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (x : E) :
    |max (u x) 0| ^ p₀ ≤ |u x| ^ p₀ := by sorry
