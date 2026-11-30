-- Prove2me | Theorems.hex_fc.hex_af.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_badCase_iff_incidence_with_movableWitness
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_badCase_iff_incidence_with_movableWitness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:54.428803+00:00
-- url     : https://prove2.me/theorems/fcaf56d1-282b-530a-af30-95769d03c203
-- title:
--   Route B: exists bad Case iff incidence with movable Witness
-- statement:
--   Exact finite-union characterization, under the geometric assertion that
--   all relevant mixed incidences possess a positive movable witness.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMixedFaceIncidence.lean#L156-L181
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMixedFaceIncidence.lean#L156-L181

import Definitions.hex_ec.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMovableParameterSpace
import Definitions.hex_1d.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceIncidence
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_badCase_iff_incidence_with_movableWitness
    (base : Assignment hp C) (x : MovableParameterSpace hp C) :
    (∃ κ : MixedFaceCase hp C, x ∈ mixedFaceBadSet hp C base κ) ↔
      ∃ (q : C.Cell) (w : StandardSimplex p)
        (i j : Fin (p + 1)),
        i ≠ j ∧ w i = 0 ∧ w j = 0 ∧
        (∀ r : Fin (p - 1),
          deviation hp
            (affineValue
              (Polynomials.localVertexMap hp C
                (assignmentOfMovableParameters hp C base x) q) w) r = 0) ∧
        0 < mean hp
          (affineValue
            (Polynomials.localVertexMap hp C
              (assignmentOfMovableParameters hp C base x) q) w) ∧
        HasPositiveMovableWitness hp C base x q w i j := by sorry
