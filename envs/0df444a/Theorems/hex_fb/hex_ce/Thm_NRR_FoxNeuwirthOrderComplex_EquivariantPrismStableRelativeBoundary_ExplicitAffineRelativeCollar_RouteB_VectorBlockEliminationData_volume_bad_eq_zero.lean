-- Prove2me | Theorems.hex_fb.hex_ce.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_VectorBlockEliminationData_volume_bad_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.VectorBlockEliminationData.volume_bad_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:23.931868+00:00
-- url     : https://prove2.me/theorems/fbce9413-10e9-5df3-8969-b3585993815f
-- title:
--   Vector Block Elimination Data: volume bad eq zero
-- statement:
--   Vector-fiber elimination removes the uncountable barycentric witness by
--   Fubini.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBVectorFiberElimination.lean#L82-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBVectorFiberElimination.lean#L82-L89

import Definitions.hex_4e.hex_1a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBBadSetNullity
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_ba.hex_64.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBVectorFiberElimination
set_option autoImplicit true
open NRR
open MeasureTheory
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
open EquivariantPrismGenericPerturbation
attribute [instance]
  VectorBlockEliminationData.instMeasureSpaceRest
  VectorBlockEliminationData.instSFiniteVolumeRest

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.VectorBlockEliminationData.volume_bad_eq_zero
    {p : Nat} (D : VectorBlockEliminationData p) :
    ((volume : Measure D.Rest).prod volume) D.badInSplitCoordinates = 0 := by sorry
