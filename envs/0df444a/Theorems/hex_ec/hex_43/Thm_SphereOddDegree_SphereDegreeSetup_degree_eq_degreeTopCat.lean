-- Prove2me | Theorems.hex_ec.hex_43.Thm_SphereOddDegree_SphereDegreeSetup_degree_eq_degreeTopCat
-- name    : SphereOddDegree.SphereDegreeSetup.degree_eq_degreeTopCat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:26.835527+00:00
-- url     : https://prove2.me/theorems/ec438362-7b0b-5a5a-aba0-3adde35978a5
-- title:
--   Sphere Degree Setup: degree eq degree Top Cat
-- statement:
--   **Model compatibility.** the library-sphere degree of `f` is the
--   `TopCat`-degree of its model transport `toTopCatSphereSelfMap f`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L121-L122
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L121-L122

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_eq_degreeTopCat {n : ℕ} (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) :
    S.degree hn f = S.degreeTopCat hn (toTopCatSphereSelfMap f) := by sorry
