-- Prove2me | Theorems.hex_eb.hex_a3.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_fullBoundaryPairing_eq_base_of_closed
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.fullBoundaryPairing_eq_base_of_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:45:40.53028+00:00
-- url     : https://prove2.me/theorems/eba3c591-80a4-592e-86f9-aaaada522412
-- title:
--   Relative Subdivision Cylinder Boundary: full Boundary Pairing eq base of closed
-- statement:
--   Once the base boundary chain is closed, the full cylinder boundary is exactly its cone-base
--   chain.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L173-L199
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L173-L199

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.fullBoundaryPairing_eq_base_of_closed
    (R : Type) [CommRing R] (d : Nat)
    (hclosed : BaseChainClosed R d)
    (W : (Fin (d + 1) → Delta d × Set.Icc (0 : Real) 1) → R) :
    fullBoundaryPairing R d W = basePairing R d W := by sorry
