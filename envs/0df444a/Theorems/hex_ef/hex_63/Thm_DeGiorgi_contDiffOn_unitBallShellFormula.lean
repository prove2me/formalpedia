-- Prove2me | Theorems.hex_ef.hex_63.Thm_DeGiorgi_contDiffOn_unitBallShellFormula
-- name    : DeGiorgi.contDiffOn_unitBallShellFormula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:51.740908+00:00
-- url     : https://prove2.me/theorems/ef6326fc-8bd6-5127-a060-9b140d0e5a59
-- title:
--   De Giorgi: cont Diff On unit Ball Shell Formula
-- statement:
--   The De Giorgi construction uses the cont Diff On unit Ball Shell Formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L278-L300
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L278-L300

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.contDiffOn_unitBallShellFormula
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiffOn ℝ 1 (unitBallShellFormula (d := d) u) (unitBallOuterShell (d := d)) := by sorry
