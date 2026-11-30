-- Prove2me | Theorems.hex_ff.hex_ff.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_volume_preimage_eq_zero_of_measurePreservingSplit
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.volume_preimage_eq_zero_of_measurePreservingSplit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:24.263311+00:00
-- url     : https://prove2.me/theorems/ffffb802-7cfc-5ec7-90f5-082c6a4aa4c4
-- title:
--   Route B: volume preimage eq zero of measure Preserving Split
-- statement:
--   Transport nullity from split coordinates back to the original movable
--   parameter space.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBCoordinateSplit.lean#L187-L193
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBCoordinateSplit.lean#L187-L193

import Definitions.hex_ba.hex_64.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBVectorFiberElimination
import Mathlib
import Definitions.hex_57.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCoordinateSplit
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
open EquivariantPrismGenericPerturbation
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
attribute [instance]
  SelectedVectorCoordinateSplit.instFintypeRest
  SelectedVectorCoordinateSplit.instDecidableEqRest

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.volume_preimage_eq_zero_of_measurePreservingSplit
    (S : MeasurePreservingSelectedVectorSplit hp C)
    (t : Set ((S.coordinateSplit.Rest → Real) × (Fin p → Real)))
    (ht : ((volume : Measure (S.coordinateSplit.Rest → Real)).prod volume) t = 0) :
    volume (S.measurableEquiv ⁻¹' t) = 0 := by sorry
