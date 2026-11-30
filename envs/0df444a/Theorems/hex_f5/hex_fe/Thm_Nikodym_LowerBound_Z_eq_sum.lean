-- Prove2me | Theorems.hex_f5.hex_fe.Thm_Nikodym_LowerBound_Z_eq_sum
-- name    : Nikodym.LowerBound.Z_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:51:16.480717+00:00
-- url     : https://prove2.me/theorems/f5fecc8e-246b-52f4-a0f7-a3318abb0bc9
-- title:
--   Lower Bound: Z eq sum
-- statement:
--   Blueprint G01: `Z i = ∑_{k ≤ q} coeff k (g i) • X i ^ k`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L66-L68
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L66-L68

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}

theorem Nikodym.LowerBound.Z_eq_sum (hdeg : ∀ i, (g i).natDegree = q) (i : Fin d) :
    Z g i = ∑ k ∈ range (q + 1), (g i).coeff k • X i ^ k := by sorry
