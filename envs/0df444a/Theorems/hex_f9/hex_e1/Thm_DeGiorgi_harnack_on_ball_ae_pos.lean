-- Prove2me | Theorems.hex_f9.hex_e1.Thm_DeGiorgi_harnack_on_ball_ae_pos
-- name    : DeGiorgi.harnack_on_ball_ae_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:12.003347+00:00
-- url     : https://prove2.me/theorems/f9e19f5d-fb27-525b-95b4-63494a9ceb2e
-- title:
--   De Giorgi: harnack on ball ae pos
-- statement:
--   The De Giorgi construction uses the harnack on ball ae pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L237-L259
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L237-L259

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

theorem DeGiorgi.harnack_on_ball_ae_pos
    (hd : 2 < (d : ℝ))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : NormalizedEllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ}
    (hu_pos : ∀ᵐ x ∂ ballMeasure x₀ R, 0 < u x)
    (hsol : IsSolution A.1 u) :
    essSup u (ballMeasure x₀ (R / 2 : ℝ)) ≤
      Real.exp (C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)) *
        essInf u (ballMeasure x₀ (R / 2 : ℝ)) := by sorry
