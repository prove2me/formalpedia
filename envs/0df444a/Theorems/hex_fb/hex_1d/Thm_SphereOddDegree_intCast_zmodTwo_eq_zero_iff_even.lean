-- Prove2me | Theorems.hex_fb.hex_1d.Thm_SphereOddDegree_intCast_zmodTwo_eq_zero_iff_even
-- name    : SphereOddDegree.intCast_zmodTwo_eq_zero_iff_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:37:59.628211+00:00
-- url     : https://prove2.me/theorems/fb1d9f67-12c8-50ce-aaa6-d109addd39af
-- title:
--   Sphere Odd Degree: int Cast zmod Two eq zero iff even
-- statement:
--   For an integer `z`, its reduction in `ZMod 2` is `0` iff `z` is even.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L35-L36
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L35-L36

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.intCast_zmodTwo_eq_zero_iff_even (z : ℤ) : (z : ZMod 2) = 0 ↔ Even z := by sorry
