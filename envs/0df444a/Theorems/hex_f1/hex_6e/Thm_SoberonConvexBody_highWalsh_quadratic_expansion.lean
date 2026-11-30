-- Prove2me | Theorems.hex_f1.hex_6e.Thm_SoberonConvexBody_highWalsh_quadratic_expansion
-- name    : SoberonConvexBody.highWalsh_quadratic_expansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:54.516374+00:00
-- url     : https://prove2.me/theorems/f16e6381-33fe-574c-875c-19a971b301a2
-- title:
--   Soberon Convex Body: high Walsh quadratic expansion
-- statement:
--   Exact low equations are the zero-error special case.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L223-L240
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L223-L240

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.highWalsh_quadratic_expansion
    (tau : ℝ) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c,
        |eps| < eps0 → UnitCfg c →
        (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
          walsh (radialMeasure tau eps) c I = 0) →
        ∃ q : Fin 4 → E4,
          Tensors.IsONFrame q ∧
          ‖highWalsh (radialMeasure tau eps) c -
            eps • scaledObstruction tau q‖ ≤ C * eps^2 := by sorry
