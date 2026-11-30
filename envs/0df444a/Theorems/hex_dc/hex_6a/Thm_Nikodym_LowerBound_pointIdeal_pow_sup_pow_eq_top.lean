-- Prove2me | Theorems.hex_dc.hex_6a.Thm_Nikodym_LowerBound_pointIdeal_pow_sup_pow_eq_top
-- name    : Nikodym.LowerBound.pointIdeal_pow_sup_pow_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:30:51.81974+00:00
-- url     : https://prove2.me/theorems/dc6a0a48-f5e2-5b8c-99e0-d0e1e3697b43
-- title:
--   Lower Bound: point Ideal pow sup pow eq top
-- statement:
--   Blueprint G02: powers of the point ideals of two distinct points are comaximal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L54-L56
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L54-L56

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x y : Fin d → K}

theorem Nikodym.LowerBound.pointIdeal_pow_sup_pow_eq_top (hxy : x ≠ y) (r s : ℕ) :
    pointIdeal x ^ r ⊔ pointIdeal y ^ s = ⊤ := by sorry
