-- Prove2me | Theorems.hex_df.hex_81.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_hasPositiveInteriorZero_iff_of_vertex_pos
-- name    : NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.hasPositiveInteriorZero_iff_of_vertex_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:31.82765+00:00
-- url     : https://prove2.me/theorems/df81f5bb-8de4-5176-b494-320dff6e95b7
-- title:
--   Coordinate Affine Vertex Map: has Positive Interior Zero iff of vertex pos
-- statement:
--   For a coordinatewise-positive affine map, every deviation zero has positive mean.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L193-L209
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L193-L209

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
open NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap

theorem NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.hasPositiveInteriorZero_iff_of_vertex_pos
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (hpos : ∀ c i, 0 < F.vertexValue c i)
    (s : Simplex p (p - 1)) :
    F.HasPositiveInteriorZero hp s ↔ (F.deviation hp).HasInteriorZero s := by sorry
