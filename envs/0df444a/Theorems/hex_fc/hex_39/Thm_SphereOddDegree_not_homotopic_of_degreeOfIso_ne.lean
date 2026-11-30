-- Prove2me | Theorems.hex_fc.hex_39.Thm_SphereOddDegree_not_homotopic_of_degreeOfIso_ne
-- name    : SphereOddDegree.not_homotopic_of_degreeOfIso_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:55.891828+00:00
-- url     : https://prove2.me/theorems/fc39002d-c2f9-597b-89cb-fe4adb5effc8
-- title:
--   Sphere Odd Degree: not homotopic of degree Of Iso ne
-- statement:
--   **Maps of different degree are not homotopic** (raw `C(Sphere n, Sphere n)`
--   form, conditional on the prism operator).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L94-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L94-L98

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.not_homotopic_of_degreeOfIso_ne (prism : SingularPrismOperator) {n : ℕ}
    (e : SphereTopHomologyIso n) {f g : C(Sphere n, Sphere n)}
    (h : degreeOfIso e f ≠ degreeOfIso e g) :
    ¬ ContinuousMap.Homotopic f g := by sorry
