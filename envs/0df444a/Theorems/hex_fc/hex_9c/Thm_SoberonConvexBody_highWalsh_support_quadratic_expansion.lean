-- Prove2me | Theorems.hex_fc.hex_9c.Thm_SoberonConvexBody_highWalsh_support_quadratic_expansion
-- name    : SoberonConvexBody.highWalsh_support_quadratic_expansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:02.406187+00:00
-- url     : https://prove2.me/theorems/fc9c7025-50af-5427-9b1b-3b462776fe78
-- title:
--   Soberon Convex Body: high Walsh support quadratic expansion
-- statement:
--   If the ten low Walsh coefficients of the Wulff body vanish, then its five
--   high Walsh coefficients have the same first-order obstruction as the exact
--   radial model, with a uniform quadratic remainder.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SupportExpansion.lean#L21-L86
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SupportExpansion.lean#L21-L86

import Mathlib
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
import Definitions.hex_5d.hex_21.Def_SoberonConvexBody_SupportExpansion
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.highWalsh_support_quadratic_expansion (tau : ℝ) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c,
        |eps| < eps0 → UnitCfg c →
        (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
          walsh (supportMeasure tau eps) c I = 0) →
        ∃ q : Fin 4 → E4,
          Tensors.IsONFrame q ∧
          ‖highWalsh (supportMeasure tau eps) c -
            eps • scaledObstruction tau q‖ ≤ C * eps^2 := by sorry
