-- Prove2me | Theorems.hex_e7.hex_cd.Thm_SphereOddDegree_toTopCatSphereSelfMap_comp
-- name    : SphereOddDegree.toTopCatSphereSelfMap_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:40:31.489551+00:00
-- url     : https://prove2.me/theorems/e7cd6def-bff9-5b5f-9634-0bdc5f34322b
-- title:
--   Sphere Odd Degree: to Top Cat Sphere Self Map comp
-- statement:
--   The transport is functorial: it turns composition of continuous maps into
--   composition of `TopCat` morphisms (in the same order).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L71-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L71-L75

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.toTopCatSphereSelfMap_comp {n : ℕ} (f g : C(Sphere n, Sphere n)) :
    toTopCatSphereSelfMap (g.comp f)
      = toTopCatSphereSelfMap f ≫ toTopCatSphereSelfMap g := by sorry
