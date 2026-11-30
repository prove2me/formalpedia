-- Prove2me | Theorems.hex_f5.hex_77.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_FiniteSimplexDoubleBoundary_double_boundary_weighted_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary.double_boundary_weighted_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:20.746778+00:00
-- url     : https://prove2.me/theorems/f577b89b-9393-51bd-b930-70fa9f916445
-- title:
--   Finite Simplex Double Boundary: double boundary weighted zero
-- statement:
--   Weighted finite form of `boundary ∘ boundary = 0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteSimplexDoubleBoundary.lean#L190-L252
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteSimplexDoubleBoundary.lean#L190-L252

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary.double_boundary_weighted_zero
    {R X : Type} [CommRing R]
    (n : Nat) (sigma : Delta (n + 2) → X)
    (W : (Delta n → X) → R) :
    (∑ a : Fin (n + 3),
      SimplicialChain.faceSign a *
        ∑ k : Fin (n + 2),
          SimplicialChain.faceSign k *
            W (fun x => sigma
              (cofacePoint (n + 1) a (cofacePoint n k x)))) = 0 := by sorry
