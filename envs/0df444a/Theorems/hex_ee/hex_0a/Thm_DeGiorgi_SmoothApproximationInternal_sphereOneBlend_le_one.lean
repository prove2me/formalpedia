-- Prove2me | Theorems.hex_ee.hex_0a.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_le_one
-- name    : DeGiorgi.SmoothApproximationInternal.sphereOneBlend_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:13:14.413819+00:00
-- url     : https://prove2.me/theorems/ee0a67c3-92a1-5318-9320-c7f688bd323b
-- title:
--   Smooth Approximation Internal: sphere One Blend le one
-- statement:
--   The Smooth Approximation Internal construction uses the sphere One Blend le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L120-L123
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L120-L123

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

theorem DeGiorgi.SmoothApproximationInternal.sphereOneBlend_le_one {ε : ℝ} {x : E} :
    sphereOneBlend (d := d) ε x ≤ 1 := by sorry
