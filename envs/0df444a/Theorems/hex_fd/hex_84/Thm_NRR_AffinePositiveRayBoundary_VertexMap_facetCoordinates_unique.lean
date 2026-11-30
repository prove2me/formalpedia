-- Prove2me | Theorems.hex_fd.hex_84.Thm_NRR_AffinePositiveRayBoundary_VertexMap_facetCoordinates_unique
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.facetCoordinates_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:23:26.796286+00:00
-- url     : https://prove2.me/theorems/fd844706-746c-5a24-a0c5-f76ffcdfe740
-- title:
--   Vertex Map: facet Coordinates unique
-- statement:
--   The restricted facet point is the unique facet-coordinate vector recovering all non-`k`
--   coordinates of the original simplex point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1480-L1489
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1480-L1489

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open NRR.AffinePositiveRayBoundary
variable {p : Nat}
open NRR.AffinePositiveRayBoundary.VertexMap

theorem NRR.AffinePositiveRayBoundary.VertexMap.facetCoordinates_unique
    (hp : Nat.Prime p) (w : StandardSimplex p)
    (k : Fin (p + 1)) (hk : w k = 0)
    (u : StandardSimplex (p - 1))
    (hu : ∀ i : Fin p, u (facetCoordinateIndex i) = w (k.succAbove i)) :
    u = facetCoordinates hp w k hk := by sorry
