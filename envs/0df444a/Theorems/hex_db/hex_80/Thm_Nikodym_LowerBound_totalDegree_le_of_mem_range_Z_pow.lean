-- Prove2me | Theorems.hex_db.hex_80.Thm_Nikodym_LowerBound_totalDegree_le_of_mem_range_Z_pow
-- name    : Nikodym.LowerBound.totalDegree_le_of_mem_range_Z_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:34.519515+00:00
-- url     : https://prove2.me/theorems/db80bf91-0bab-5ad1-a785-c918fcb84d9f
-- title:
--   Lower Bound: total Degree le of mem range Z pow
-- statement:
--   Blueprint G01: a product of `n` of the polynomials `Z i` has total degree at most `q n`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L159-L175
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L159-L175

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}

theorem Nikodym.LowerBound.totalDegree_le_of_mem_range_Z_pow (hdeg : ∀ i, (g i).natDegree = q) (n : ℕ) :
    ∀ p ∈ (Set.range (Z g)) ^ n, p.totalDegree ≤ q * n := by sorry
