-- Prove2me | Theorems.hex_de.hex_0e.Thm_DeGiorgi_norm_fderiv_unitBallExtension_le_of_mem_outerShell
-- name    : DeGiorgi.norm_fderiv_unitBallExtension_le_of_mem_outerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:05:18.06031+00:00
-- url     : https://prove2.me/theorems/de0e1ac5-7781-59b1-906a-d6773f25b356
-- title:
--   De Giorgi: norm fderiv unit Ball Extension le of mem outer Shell
-- statement:
--   The De Giorgi construction uses the norm fderiv unit Ball Extension le of mem outer Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L366-L430
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L366-L430

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.norm_fderiv_unitBallExtension_le_of_mem_outerShell
    {u : E → ℝ} (hu : Differentiable ℝ u) {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    ‖fderiv ℝ (unitBallExtension (d := d) u) x‖ ≤
      |u (EuclideanGeometry.inversion (0 : E) 1 x)| +
      ‖fderiv ℝ u (EuclideanGeometry.inversion (0 : E) 1 x)‖ := by sorry
