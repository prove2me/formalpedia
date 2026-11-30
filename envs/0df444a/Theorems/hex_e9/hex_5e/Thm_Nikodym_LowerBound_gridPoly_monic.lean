-- Prove2me | Theorems.hex_e9.hex_5e.Thm_Nikodym_LowerBound_gridPoly_monic
-- name    : Nikodym.LowerBound.gridPoly_monic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:29:25.182078+00:00
-- url     : https://prove2.me/theorems/e95e513f-01ec-5332-a39b-d39ce221fd4a
-- title:
--   Lower Bound: grid Poly monic
-- statement:
--   Blueprint G01: the grid polynomial is monic.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L261-L262
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L261-L262

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] {d : ℕ}

theorem Nikodym.LowerBound.gridPoly_monic : (gridPoly F K).Monic := by sorry
