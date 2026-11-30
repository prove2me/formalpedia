-- Prove2me | Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
-- name    : SphereOddDegree.degreeOfIso_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:46:57.803153+00:00
-- url     : https://prove2.me/theorems/fa1d07c0-062c-4cf7-843e-9916bde4360f
-- title:
--   Sphere Odd Degree: degree Of Iso id
-- statement:
--   The degree of the identity map is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L173-L177
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L173-L177

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_id {n : ℕ}
    (e : (singularHomologyℤ n).obj (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ) :
    degreeOfIso e (ContinuousMap.id (Sphere n)) = 1 := by sorry
