-- Prove2me | Theorems.hex_f9.hex_d4.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_upperPairing_tupleBoundaryWeight
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.upperPairing_tupleBoundaryWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:53.681148+00:00
-- url     : https://prove2.me/theorems/f9d409f5-309e-5512-baf2-77163099c856
-- title:
--   Relative Subdivision Cylinder Boundary: upper Pairing tuple Boundary Weight
-- statement:
--   The upper barycentric boundary of a tuple boundary is the signed sum of the upper boundaries
--   inside the ambient spatial sides.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L350-L360
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L350-L360

import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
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
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.upperPairing_tupleBoundaryWeight
    (R : Type) [CommRing R] (d : Nat)
    (W : (Fin (d + 1) → Delta (d + 1) × Set.Icc (0 : Real) 1) → R) :
    RelativeSubdivisionCylinderCombinatorics.Oriented.upperPairing R (d + 1)
        (tupleBoundaryWeight (d + 1) W) =
      ∑ k : Fin (d + 2), SimplicialChain.faceSign k *
        RelativeSubdivisionCylinderCombinatorics.Oriented.upperPairing R d
          (fun v => W (sideTuple d k v)) := by sorry
