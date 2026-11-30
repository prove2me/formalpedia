-- Prove2me | Theorems.hex_f5.hex_28.Thm_SphereOddDegree_SphereDegreeSetup_degree_antipodal_intCast_zmodTwo_eq_one
-- name    : SphereOddDegree.SphereDegreeSetup.degree_antipodal_intCast_zmodTwo_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:42:17.029255+00:00
-- url     : https://prove2.me/theorems/f528ce9e-0cb1-56ee-b303-a8f1f6732ed7
-- title:
--   Sphere Degree Setup: degree antipodal int Cast zmod Two eq one
-- statement:
--   **The mod-2 degree of the antipodal map is `1`.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L169-L171
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L169-L171

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_04.hex_e2.Thm_SphereOddDegree_SphereOrientation_degree_antipodal_intCast_zmodTwo_eq_one

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_antipodal_intCast_zmodTwo_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ((S.degree hn (antipodal n) : ZMod 2)) = 1 := by sorry
