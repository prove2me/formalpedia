-- Prove2me | Theorems.hex_f1.hex_6e.Thm_Nikodym_MultiQuad_one_le_sqrt_prod
-- name    : Nikodym.MultiQuad.one_le_sqrt_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:10:45.725741+00:00
-- url     : https://prove2.me/theorems/f16e2fe7-da96-5800-ab9f-64957038f692
-- title:
--   Multi Quad: one le sqrt prod
-- statement:
--   Blueprint K03: `1 ≤ √r_T`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L180-L183
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L180-L183

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.one_le_sqrt_prod (hr1 : ∀ j, 1 < r j) (T : Finset (Fin m)) :
    1 ≤ Real.sqrt (∏ j ∈ T, (r j : ℝ)) := by sorry
