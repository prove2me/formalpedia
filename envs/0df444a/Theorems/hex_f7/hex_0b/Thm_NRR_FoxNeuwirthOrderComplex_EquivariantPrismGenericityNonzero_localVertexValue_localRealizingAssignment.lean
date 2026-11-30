-- Prove2me | Theorems.hex_f7.hex_0b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_localVertexValue_localRealizingAssignment
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.localVertexValue_localRealizingAssignment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:49.760565+00:00
-- url     : https://prove2.me/theorems/f70ba6f1-55eb-5410-a4a1-7fcc256e5392
-- title:
--   Equivariant Prism Genericity Nonzero: local Vertex Value local Realizing Assignment
-- statement:
--   The prescribed vectors are reconstructed at every vertex of the selected local simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L525-L534
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L525-L534

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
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
open MvPolynomial
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
open ReferenceAffineOrbitCount
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.localVertexValue_localRealizingAssignment
    (hp : Nat.Prime p) (N L : Nat) (q : PrismCell hp N L)
    (target : Fin (p + 1) → Fin p → Real)
    (i : Fin (p + 1)) :
    localVertexValue hp N L
      (localRealizingAssignment hp N L q target) q i = target i := by sorry
