-- Prove2me | Theorems.hex_e6.hex_e8.Thm_DeGiorgi_hasFDerivWithinAt_inversion_unitBallInnerShell
-- name    : DeGiorgi.hasFDerivWithinAt_inversion_unitBallInnerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:03:12.846307+00:00
-- url     : https://prove2.me/theorems/e6e8340c-fc7e-5885-9e0f-1414ac388a6b
-- title:
--   De Giorgi: has FDeriv Within At inversion unit Ball Inner Shell
-- statement:
--   The De Giorgi construction uses the has FDeriv Within At inversion unit Ball Inner Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L132-L143
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L132-L143

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.hasFDerivWithinAt_inversion_unitBallInnerShell {x : E}
    (hx : x ∈ unitBallInnerShell (d := d)) :
    HasFDerivWithinAt (EuclideanGeometry.inversion (0 : E) 1)
      (((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E))
      (unitBallInnerShell (d := d)) x := by sorry
