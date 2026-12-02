-- Prove2me | Theorems.hex_e9.hex_02.Thm_DeGiorgi_norm_smoothGradToLp_eq
-- name    : DeGiorgi.norm_smoothGradToLp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:57:14.29787+00:00
-- url     : https://prove2.me/theorems/e902abf3-f14b-53f4-89c3-69965091f43b
-- title:
--   De Giorgi: norm smooth Grad To Lp eq
-- statement:
--   Norm of the `L²` gradient class carried by a smooth test function.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L285-L290
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L285-L290

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.norm_smoothGradToLp_eq
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    ‖smoothGradToLp hΩ hu‖ =
      (∫ x, ‖smoothGradField u x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by sorry
