-- Prove2me | Theorems.hex_f4.hex_e3.Thm_SphereOddDegree_degreeOfIso_eq_of_homotopic
-- name    : SphereOddDegree.degreeOfIso_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:07.884987+00:00
-- url     : https://prove2.me/theorems/f4e3cba5-db84-4097-9962-b47ba60302ca
-- title:
--   Sphere Odd Degree: degree Of Iso eq of homotopic
-- statement:
--   **Conditional homotopy invariance of the degree.**
--
--   Assuming the prism operator, homotopic self-maps of `Sphere n` have equal degree
--   (relative to any chosen identification `e : Hₙ(Sⁿ; ℤ) ≅ ℤ`). This is the form the
--   sphere-degree theory consumes: the integer degree is a homotopy invariant.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L250-L256
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L250-L256

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_eq_of_homotopic
    (prism : SingularPrismOperator) {n : ℕ}
    (e : (singularHomologyℤ n).obj (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ)
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    degreeOfIso e f = degreeOfIso e g := by sorry
