-- Prove2me | Theorems.hex_f6.hex_1f.Thm_NRR_AffinePositiveRayBoundary_VertexMap_alternating_facetIndex_sum_eq_zero_of_certificate
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.alternating_facetIndex_sum_eq_zero_of_certificate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:05.465606+00:00
-- url     : https://prove2.me/theorems/f61f2f7f-c5c4-5e99-b4d5-9ea2bab64e0e
-- title:
--   Vertex Map: alternating facet Index sum eq zero of certificate
-- statement:
--   Local affine Stokes theorem from the explicit boundary certificate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L2366-L2414
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L2366-L2414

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.alternating_facetIndex_sum_eq_zero_of_certificate
    (hp : Nat.Prime p) (V : VertexMap p)
    (C : RayBoundaryCertificate hp V) :
    ∑ k : Fin (p + 1), facetIndex hp V k = 0 := by sorry
