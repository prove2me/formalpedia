-- Prove2me | Theorems.hex_e7.hex_6c.Thm_Nikodym_LowerBound_hilbert_le_degree_mul_choose_of_infinite
-- name    : Nikodym.LowerBound.hilbert_le_degree_mul_choose_of_infinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:20:31.738035+00:00
-- url     : https://prove2.me/theorems/e76ce425-8dcb-599c-a55b-ab7d474505d0
-- title:
--   Lower Bound: hilbert le degree mul choose of infinite
-- statement:
--   Blueprint A08 over an infinite field: **the uniform Hilbert upper bound**
--   `hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I)` for a prime `I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L78-L82
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L78-L82

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
variable [Infinite K]

theorem Nikodym.LowerBound.hilbert_le_degree_mul_choose_of_infinite (I : Ideal (MvPolynomial (Fin d) K))
    [I.IsPrime] (t : ℕ) : hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I) := by sorry
