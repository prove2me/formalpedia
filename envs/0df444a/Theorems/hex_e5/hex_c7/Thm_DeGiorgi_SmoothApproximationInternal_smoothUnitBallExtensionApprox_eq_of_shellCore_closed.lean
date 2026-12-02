-- Prove2me | Theorems.hex_e5.hex_c7.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_of_shellCore_closed
-- name    : DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_of_shellCore_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:13:47.964652+00:00
-- url     : https://prove2.me/theorems/e5c798aa-9f2e-5bc0-a739-e7b0cc93d30f
-- title:
--   Smooth Approximation Internal: smooth Unit Ball Extension Approx eq of shell Core closed
-- statement:
--   The Smooth Approximation Internal construction uses the smooth Unit Ball Extension Approx eq of shell Core closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L225-L236
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L225-L236

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]

theorem DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_of_shellCore_closed {ε : ℝ}
    (hε : 0 < ε) {ψ : E → ℝ} {x : E}
    (hxl : 1 + ε ≤ ‖x‖) (hxr : ‖x‖ ≤ 2 - ε) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by sorry
