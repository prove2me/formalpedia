-- Prove2me | Theorems.hex_dc.hex_c9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ChartMapCollarRepresentation_seamCompatible_of_boundary
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation.seamCompatible_of_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:53:03.177411+00:00
-- url     : https://prove2.me/theorems/dcc92feb-68b5-54c7-b8fd-503a58dc0316
-- title:
--   Chart Map Collar Representation: seam Compatible of boundary
-- statement:
--   Upper and lower boundary representations by the same chart map supply a composition seam.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChartMapCollarRepresentation.lean#L111-L142
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChartMapCollarRepresentation.lean#L111-L142

import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
import Definitions.hex_6e.hex_8b.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChartMapCollarRepresentation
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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open CompatibleRefinedChartHomotopy
variable {p N A B M L : Nat}
variable {hp : Nat.Prime p}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation.seamCompatible_of_boundary
    {A₀ B₀ M₀ L₀ B₁ M₁ L₁ : Nat}
    (C : RelativeAffineCellSystem hp A₀ B₀ M₀ L₀)
    (D : RelativeAffineCellSystem hp B₀ B₁ M₁ L₁)
    (K : ChartMap hp N)
    (VC : GlobalVertex hp C → Fin p → Real)
    (VD : GlobalVertex hp D → Fin p → Real)
    (hC : RepresentsAtTime C K VC 1)
    (hD : RepresentsAtTime D K VD 0) :
    SeamCompatible C D VC VD := by sorry
