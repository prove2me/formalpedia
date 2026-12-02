-- Prove2me | Theorems.hex_fc.hex_ec.Thm_DeGiorgi_integrableOn_posPart_pow_of_integrableOn_abs_pow
-- name    : DeGiorgi.integrableOn_posPart_pow_of_integrableOn_abs_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:51:56.622272+00:00
-- url     : https://prove2.me/theorems/fcec8ff3-c021-5442-8c14-9bc19425de71
-- title:
--   De Giorgi: integrable On pos Part pow of integrable On abs pow
-- statement:
--   The De Giorgi construction uses the integrable On pos Part pow of integrable On abs pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L280-L292
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L280-L292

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

theorem DeGiorgi.integrableOn_posPart_pow_of_integrableOn_abs_pow
    {s : Set E} {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hu_aesm : AEStronglyMeasurable u (volume.restrict s))
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) s volume) :
    IntegrableOn (fun z => |max (u z) 0| ^ p₀) s volume := by sorry
