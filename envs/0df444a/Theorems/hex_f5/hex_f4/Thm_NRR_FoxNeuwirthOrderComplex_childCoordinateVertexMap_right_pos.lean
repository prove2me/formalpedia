-- Prove2me | Theorems.hex_f5.hex_f4.Thm_NRR_FoxNeuwirthOrderComplex_childCoordinateVertexMap_right_pos
-- name    : NRR.FoxNeuwirthOrderComplex.childCoordinateVertexMap_right_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:34.427743+00:00
-- url     : https://prove2.me/theorems/f5f41854-b6d0-5a7b-906b-afe90c456460
-- title:
--   Fox Neuwirth Order Complex: child Coordinate Vertex Map right pos
-- statement:
--   Vertex values are strictly positive at the upper endpoint.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L332-L339
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L332-L339

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex

theorem NRR.FoxNeuwirthOrderComplex.childCoordinateVertexMap_right_pos
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (C : BodySpace K A) :
    ∀ c i, 0 < (childCoordinateVertexMap hp hA phi (C, SignedInterval.right)).vertexValue c i := by sorry
