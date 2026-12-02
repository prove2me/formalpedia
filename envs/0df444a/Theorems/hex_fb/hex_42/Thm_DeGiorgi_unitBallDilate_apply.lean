-- Prove2me | Theorems.hex_fb.hex_42.Thm_DeGiorgi_unitBallDilate_apply
-- name    : DeGiorgi.unitBallDilate_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:47:50.397825+00:00
-- url     : https://prove2.me/theorems/fb42b3b1-14df-551f-9541-53ec859d7dd5
-- title:
--   De Giorgi: unit Ball Dilate apply
-- statement:
--   The De Giorgi construction uses the unit Ball Dilate apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Rescaling.lean#L26-L27
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Rescaling.lean#L26-L27

import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
import Definitions.hex_dc.hex_bf.Def_DeGiorgi_UnitBallApproximationCore_Rescaling
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.unitBallDilate_apply (lam : ℝ) (u : E → ℝ) (x : E) :
    unitBallDilate (d := d) lam u x = u (lam⁻¹ • x) := by sorry
