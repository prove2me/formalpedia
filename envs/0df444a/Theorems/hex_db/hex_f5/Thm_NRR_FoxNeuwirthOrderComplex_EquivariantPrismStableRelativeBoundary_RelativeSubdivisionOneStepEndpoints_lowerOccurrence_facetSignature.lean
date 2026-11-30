-- Prove2me | Theorems.hex_db.hex_f5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_lowerOccurrence_facetSignature
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.lowerOccurrence_facetSignature
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:21.685183+00:00
-- url     : https://prove2.me/theorems/dbf5143f-0d79-51df-8a4c-baab67524db2
-- title:
--   Relative Subdivision One Step Endpoints: lower Occurrence facet Signature
-- statement:
--   Vertex signature of the coarse lower endpoint.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L196-L211
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L196-L211

import Definitions.hex_7e.hex_95.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepCells
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EndpointFaceRefinement
open RefinedAffineMap
open EquivariantPrismVertexParameters
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.lowerOccurrence_facetSignature
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp N) (i : Fin p) :
    (RelativeSubdivisionOneStepCells.cellSystem hp N).facetSignature (lowerOccurrence hp N q) i =
      lowerCylinderPoint (RefinedAffineMap.vertex hp N q
        (Fin.cast (Nat.sub_add_cancel hp.pos).symm i)) := by sorry
