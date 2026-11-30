-- Prove2me | Theorems.hex_e8.hex_7a.Thm_SoberonConvexBody_highWalsh_supportBody_radialSet_le
-- name    : SoberonConvexBody.highWalsh_supportBody_radialSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:39.272073+00:00
-- url     : https://prove2.me/theorems/e87afbb7-942e-5a18-bc36-ba086cf2493b
-- title:
--   Soberon Convex Body: high Walsh support Body radial Set le
-- statement:
--   Vector form of `supportBody_walsh_radialSet_le` for the five high Walsh
--   coefficients.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L316-L369
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L316-L369

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.highWalsh_supportBody_radialSet_le
    {tau eps L M D : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hDL : L^2 / 8 ≤ D) (hDM : M^2 ≤ D)
    (hlip : ∀ u v : E4, ‖u‖ = 1 → ‖v‖ = 1 →
      |angularPerturbation tau v - angularPerturbation tau u| ≤ L * ‖v - u‖)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 1)
    (heL : |eps| * L ≤ 1 / 8)
    (hsmallD : D * eps^2 ≤ 1 / 4)
    (hdelta : 2 * D * eps^2 < 1)
    (c : HyperplaneCfg) :
    ‖highWalsh (supportMeasure tau eps) c -
      highWalsh (radialMeasure tau eps) c‖ ≤
      1280 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by sorry
