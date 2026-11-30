-- Prove2me | Theorems.hex_e3.hex_da.Thm_Nikodym_LowerBound_Z_grid_mem_pointIdeal
-- name    : Nikodym.LowerBound.Z_grid_mem_pointIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:30:44.555212+00:00
-- url     : https://prove2.me/theorems/e3da3a93-c196-4433-9a9f-2e5f06bd5e5c
-- title:
--   Lower Bound: Z grid mem point Ideal
-- statement:
--   Blueprint G01: for the grid polynomials, `Z i` lies in the point ideal of every grid point.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L278-L282
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L278-L282

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] {d : ℕ}
variable {F}
variable {K}

theorem Nikodym.LowerBound.Z_grid_mem_pointIdeal (x : Fin d → F) (i : Fin d) :
    Z (fun _ ↦ gridPoly F K) i ∈ pointIdeal (fun i ↦ algebraMap F K (x i)) := by sorry
