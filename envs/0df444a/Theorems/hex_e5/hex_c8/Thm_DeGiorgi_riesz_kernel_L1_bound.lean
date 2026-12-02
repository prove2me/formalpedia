-- Prove2me | Theorems.hex_e5.hex_c8.Thm_DeGiorgi_riesz_kernel_L1_bound
-- name    : DeGiorgi.riesz_kernel_L1_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:42:02.60438+00:00
-- url     : https://prove2.me/theorems/e5c80b23-bf50-5993-b884-71607ca0bd5a
-- title:
--   De Giorgi: riesz kernel L1 bound
-- statement:
--   The De Giorgi construction uses the riesz kernel L1 bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L830-L869
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L830-L869

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.riesz_kernel_L1_bound
    {R : ℝ} (hR : 0 < R) (x : E) (hx : x ∈ Metric.ball (0 : E) R) :
    ∫ y in Metric.ball (0 : E) R,
      ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume ≤
    ↑d * (volume (Metric.ball (0 : E) 1)).toReal * (2 * R) := by sorry
