-- Prove2me | Theorems.hex_eb.hex_e1.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBEndpointFacetTargets_oneStepLowerFacetTarget_determinant_ne_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets.oneStepLowerFacetTarget_determinant_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:59:01.732355+00:00
-- url     : https://prove2.me/theorems/ebe14090-1cef-53c1-aa7b-36d04b181a1f
-- title:
--   Route BEndpoint Facet Targets: one Step Lower Facet Target determinant ne zero
-- statement:
--   The selected target facet is regular.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBEndpointFacetTargets.lean#L259-L278
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBEndpointFacetTargets.lean#L259-L278

import Definitions.hex_81.hex_1e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetWitnessRealization
import Definitions.hex_e8.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackIteratedAffinePullback
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_f3.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBEndpointFacetTargets
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open CompatibleRefinedChartHomotopy
open CompatibleChartMapOneStep
open EndpointStackIteratedAffinePullback
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets.oneStepLowerFacetTarget_determinant_ne_zero
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : StableRegularApproximation hp F)
    (q : (RelativeSubdivisionOneStepCells.cellSystem hp A.toRegularApproximation.level).Cell)
    (k : Fin (p + 1)) :
    facetDeterminant hp (⟨oneStepLowerFacetTarget hp A q k⟩ : VertexMap p) k ≠ 0 := by sorry
