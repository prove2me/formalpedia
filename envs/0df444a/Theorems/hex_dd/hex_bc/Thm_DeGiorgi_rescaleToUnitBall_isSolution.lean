-- Prove2me | Theorems.hex_dd.hex_bc.Thm_DeGiorgi_rescaleToUnitBall_isSolution
-- name    : DeGiorgi.rescaleToUnitBall_isSolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:09:30.595508+00:00
-- url     : https://prove2.me/theorems/ddbc0359-76af-57bf-bfad-e847404cefb3
-- title:
--   De Giorgi: rescale To Unit Ball is Solution
-- statement:
--   Transport solutions on `B(x₀, R)` to the unit ball via affine pullback.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallScaling.lean#L723-L731
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallScaling.lean#L723-L731

import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
attribute [simp] rescaleToUnitBall_transportFromUnitBall

theorem DeGiorgi.rescaleToUnitBall_isSolution
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : EllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ}
    (hsol : IsSolution A u) :
    IsSolution (rescaleCoeffToUnitBall (d := d) hR A)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u) := by sorry
