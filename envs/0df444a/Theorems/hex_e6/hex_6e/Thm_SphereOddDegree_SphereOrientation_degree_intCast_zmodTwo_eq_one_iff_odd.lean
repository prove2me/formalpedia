-- Prove2me | Theorems.hex_e6.hex_6e.Thm_SphereOddDegree_SphereOrientation_degree_intCast_zmodTwo_eq_one_iff_odd
-- name    : SphereOddDegree.SphereOrientation.degree_intCast_zmodTwo_eq_one_iff_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:57:47.594056+00:00
-- url     : https://prove2.me/theorems/e66e847c-f1bf-550e-9c13-95cda8693f82
-- title:
--   Sphere Orientation: degree int Cast zmod Two eq one iff odd
-- statement:
--   The reduction of the integer degree to `ZMod 2` is `1` iff the degree is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L179-L181
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L179-L181

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_intCast_zmodTwo_eq_one_iff_odd {n : ℕ} (f : C(Sphere n, Sphere n)) :
    ((o.degree f : ZMod 2) = 1) ↔ Odd (o.degree f) := by sorry
