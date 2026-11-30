-- Prove2me | Theorems.hex_f1.hex_44.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularSimplices_ext
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularSimplices_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:21:14.001712+00:00
-- url     : https://prove2.me/theorems/f144b6b8-2e05-4a7c-a06f-9c4dc0f14f29
-- title:
--   Affine Barycentric Subdivision: singular Simplices ext
-- statement:
--   Two singular simplices coincide as soon as their associated continuous maps
--   do (`toSSetObjEquiv` is injective).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L133-L135
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L133-L135

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.singularSimplices_ext {X : TopCat.{0}} {n : ℕ} {a b : singularSimplices X n}
    (h : singularSimplexAsContinuousMap X n a = singularSimplexAsContinuousMap X n b) : a = b := by sorry
