-- Prove2me | Theorems.hex_e1.hex_29.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_mixedFaceScalarFiber_subset_singleton
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.mixedFaceScalarFiber_subset_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:13.735656+00:00
-- url     : https://prove2.me/theorems/e129f2b2-6942-5228-832b-d9ef13617259
-- title:
--   Route B: mixed Face Scalar Fiber subset singleton
-- statement:
--   A nonzero deviation coefficient forces every bad scalar to equal one
--   explicit value.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBAffineFibers.lean#L180-L197
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBAffineFibers.lean#L180-L197

import Definitions.hex_1d.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceIncidence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_28.hex_b6.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBAffineFibers
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open FoxNeuwirthOrderComplex
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.mixedFaceScalarFiber_subset_singleton
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (κ : MixedFaceCase hp C) (w : StandardSimplex p)
    (r : Fin (p - 1))
    (hr : deviationOrbitCoefficient hp C κ w r ≠ 0) :
    mixedFaceScalarFiber hp C base x κ w ⊆
      {-deviationFiberIntercept hp C base x κ w r /
        deviationOrbitCoefficient hp C κ w r} := by sorry
