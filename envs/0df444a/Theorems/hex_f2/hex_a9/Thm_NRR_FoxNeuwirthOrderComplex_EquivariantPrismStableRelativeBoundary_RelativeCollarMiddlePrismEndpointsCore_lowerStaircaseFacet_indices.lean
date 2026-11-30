-- Prove2me | Theorems.hex_f2.hex_a9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeCollarMiddlePrismEndpointsCore_lowerStaircaseFacet_indices
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore.lowerStaircaseFacet_indices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:26.127885+00:00
-- url     : https://prove2.me/theorems/f2a942e2-d43e-5702-81bc-e911844fc34d
-- title:
--   Relative Collar Middle Prism Endpoints Core: lower Staircase Facet indices
-- statement:
--   In an unrefined staircase simplex, a facet is entirely at time zero only when it is the
--   final facet of the final staircase simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpointsCore.lean#L45-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpointsCore.lean#L45-L72

import Definitions.hex_26.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrism
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
import Definitions.hex_07.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open SphereOddDegree
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore
open EndpointFaceRefinement
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismVertexParameters
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open ExplicitAffineRelativeCollar
open RelativeCollarMiddlePrism
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore.lowerStaircaseFacet_indices
    (hp : Nat.Prime p) (k : Fin p) (j : Fin (p + 1))
    (h : ∀ i : Fin p, staircaseTime k (j.succAbove i) = 0) :
    k = lowerStaircaseIndex hp ∧ j = Fin.last p := by sorry
