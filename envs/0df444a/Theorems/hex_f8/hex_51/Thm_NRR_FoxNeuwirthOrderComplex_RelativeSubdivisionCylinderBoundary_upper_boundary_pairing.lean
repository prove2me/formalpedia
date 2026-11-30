-- Prove2me | Theorems.hex_f8.hex_51.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_upper_boundary_pairing
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.upper_boundary_pairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:31.263357+00:00
-- url     : https://prove2.me/theorems/f85176e2-a177-5478-a7f7-464e494118f7
-- title:
--   Relative Subdivision Cylinder Boundary: upper boundary pairing
-- statement:
--   Boundary of an upper barycentric tuple, expressed on the original boundary faces.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L222-L240
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L222-L240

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.upper_boundary_pairing
    (R : Type) [CommRing R] (d : Nat)
    (W : (Fin (d + 1) → Delta (d + 1) × Set.Icc (0 : Real) 1) → R) :
    (∑ pi : Equiv.Perm (Fin (d + 2)),
      permSignCoeff R pi *
        tupleBoundaryWeight (d + 1) W (RelativeSubdivisionCylinderCombinatorics.upperBoundaryVertex (d + 1) pi)) =
      ∑ k : Fin (d + 2),
        SimplicialChain.faceSign k *
          ∑ rho : Equiv.Perm (Fin (d + 1)),
            permSignCoeff R rho *
              W (fun i => RelativeSubdivisionCylinderCombinatorics.sidePoint d k (RelativeSubdivisionCylinderCombinatorics.upperBoundaryVertex d rho i)) := by sorry
