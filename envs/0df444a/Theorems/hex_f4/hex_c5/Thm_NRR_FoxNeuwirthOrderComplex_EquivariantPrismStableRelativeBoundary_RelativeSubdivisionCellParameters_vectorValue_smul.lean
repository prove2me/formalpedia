-- Prove2me | Theorems.hex_f4.hex_c5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionCellParameters_vectorValue_smul
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters.vectorValue_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:27.476393+00:00
-- url     : https://prove2.me/theorems/f4c5ff7c-085c-5b7a-94f9-c07b659ac524
-- title:
--   Relative Subdivision Cell Parameters: vector Value smul
-- statement:
--   Relative-collar assignments are prime-equivariant by the diagonal orbit quotient.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCellParameters.lean#L458-L474
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCellParameters.lean#L458-L474

import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_24.hex_03.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCellParameters
import Theorems.hex_28.hex_e6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_Parameters_vectorValue_smul
import Theorems.hex_4d.hex_40.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismVertexParameters_vectorValue_smul

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open NRR
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open FoxNeuwirthOrderComplex
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open EquivariantPrismVertexParameters
open StableCollarRelativeSubdivision
variable {p : Nat}
variable (hp : Nat.Prime p) {n : Nat}
variable (B : RelativeSubdivisionBoundary (ZMod p) (RelativeCylinder p) n)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters.vectorValue_smul
    (a : Assignment hp B) (g : PrimeSymmetry hp) (x : GlobalVertex hp B) :
    vectorValue hp B a (g • x) = g • vectorValue hp B a x := by sorry
