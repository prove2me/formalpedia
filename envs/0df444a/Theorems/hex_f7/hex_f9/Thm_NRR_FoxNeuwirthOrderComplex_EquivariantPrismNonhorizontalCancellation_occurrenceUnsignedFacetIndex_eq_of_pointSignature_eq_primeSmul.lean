-- Prove2me | Theorems.hex_f7.hex_f9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_occurrenceUnsignedFacetIndex_eq_of_pointSignature_eq_primeSmul
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.occurrenceUnsignedFacetIndex_eq_of_pointSignature_eq_primeSmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:43:28.506132+00:00
-- url     : https://prove2.me/theorems/f7f9a781-3346-5cdc-8f27-90bdd0eff3ed
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: occurrence Unsigned Facet Index eq of point Signature eq prime Smul
-- statement:
--   Prime-equivalent ordered geometric occurrence signatures have equal unsigned indices for every
--   compatible assignment.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1276-L1295
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1276-L1295

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.occurrenceUnsignedFacetIndex_eq_of_pointSignature_eq_primeSmul
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L)
    (o o' : FacetOccurrence hp N L) (g : PrimeSymmetry hp)
    (h : occurrencePointSignature hp N L o =
      fun i => g • occurrencePointSignature hp N L o' i) :
    unsignedFacetIndex hp (localVertexMap hp N L a o.1) o.2 =
      unsignedFacetIndex hp (localVertexMap hp N L a o'.1) o'.2 := by sorry
