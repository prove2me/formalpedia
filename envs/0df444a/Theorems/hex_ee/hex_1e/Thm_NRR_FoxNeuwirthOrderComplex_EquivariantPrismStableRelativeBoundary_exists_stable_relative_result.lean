-- Prove2me | Theorems.hex_ee.hex_1e.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_exists_stable_relative_result
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.exists_stable_relative_result
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:38.746892+00:00
-- url     : https://prove2.me/theorems/ee1e0648-a9ca-5637-827a-0d0e5c4d4fb0
-- title:
--   Equivariant Prism Stable Relative Boundary: exists stable relative result
-- statement:
--   Stable endpoint approximations and a boundary-relative generic prism exist for every zero-free
--   equivariant homotopy.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismStableRelativeBoundary.lean#L1015-L1022
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismStableRelativeBoundary.lean#L1015-L1022

import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Definitions.hex_07.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericPerturbation
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGlobalCancellation
open EquivariantPrismSubdivisionMargin
open EquivariantPrismHorizontalEndpointIdentification
open EndpointFaceRefinement
open RelativeCollarMiddlePrismEndpointsCore
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}
set_option maxHeartbeats 0

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.exists_stable_relative_result
    (hp : Nat.Prime p)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁) :
    ∃ (N L : Nat) (m : Real), 0 < m ∧
      Nonempty (RelativeResult hp N L H m) := by sorry
