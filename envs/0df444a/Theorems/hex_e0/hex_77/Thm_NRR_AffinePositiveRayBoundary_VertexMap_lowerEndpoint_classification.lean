-- Prove2me | Theorems.hex_e0.hex_77.Thm_NRR_AffinePositiveRayBoundary_VertexMap_lowerEndpoint_classification
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.lowerEndpoint_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:23:00.408175+00:00
-- url     : https://prove2.me/theorems/e077983b-7483-587b-ba11-f1dcb4b33c8f
-- title:
--   Vertex Map: lower Endpoint classification
-- statement:
--   Complete endpoint classification: the lower endpoint has one vanishing coordinate with positive
--   cofactor direction, and no other coordinate vanishes.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1394-L1408
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1394-L1408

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.lowerEndpoint_classification
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0) :
    0 < cofactorDirection hp V (lowerEndpointIndex hp V hregular w) ∧
      lineCoordinate hp V w (lowerParameter hp V hregular w)
          (lowerEndpointIndex hp V hregular w) = 0 ∧
      ∀ j : Fin (p + 1),
        lineCoordinate hp V w (lowerParameter hp V hregular w) j = 0 →
          j = lowerEndpointIndex hp V hregular w := by sorry
