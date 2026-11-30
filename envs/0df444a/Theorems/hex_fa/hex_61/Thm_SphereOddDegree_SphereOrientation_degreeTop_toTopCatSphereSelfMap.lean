-- Prove2me | Theorems.hex_fa.hex_61.Thm_SphereOddDegree_SphereOrientation_degreeTop_toTopCatSphereSelfMap
-- name    : SphereOddDegree.SphereOrientation.degreeTop_toTopCatSphereSelfMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:43.909654+00:00
-- url     : https://prove2.me/theorems/fa616f6a-a568-58ae-8d44-831a7dfee795
-- title:
--   Sphere Orientation: degree Top to Top Cat Sphere Self Map
-- statement:
--   **Compatibility.** The oriented raw `Sphere n` degree is the oriented
--   `TopCat`-degree of the model transport.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L137-L138
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L137-L138

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degreeTop_toTopCatSphereSelfMap {n : ℕ} (f : C(Sphere n, Sphere n)) :
    o.degree f = o.degreeTop (toTopCatSphereSelfMap f) := by sorry
