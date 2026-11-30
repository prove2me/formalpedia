-- Prove2me | Theorems.hex_f0.hex_a9.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_CoordinateAffineVertexMap_globalValue_realizationPoint
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.CoordinateAffineVertexMap.globalValue_realizationPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:10:53.545197+00:00
-- url     : https://prove2.me/theorems/f0a99920-299c-58ef-939e-7957ea235313
-- title:
--   Coordinate Affine Vertex Map: global Value realization Point
-- statement:
--   Global affine interpolation on the realization chart of a simplex is the barycentric
--   interpolation of the vertex data on that simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceSubdivisionRegular.lean#L32-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceSubdivisionRegular.lean#L32-L49

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.CoordinateAffineVertexMap.globalValue_realizationPoint
    (F : CoordinateAffineVertexMap p) (s : Simplex p (p - 1))
    (w : StandardSimplex (p - 1)) :
    F.globalValue (s.realizationPoint w) = F.value s w := by sorry
