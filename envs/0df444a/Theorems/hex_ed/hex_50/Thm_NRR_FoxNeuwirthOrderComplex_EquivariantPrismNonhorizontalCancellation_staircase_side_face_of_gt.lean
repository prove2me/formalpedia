-- Prove2me | Theorems.hex_ed.hex_50.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_staircase_side_face_of_gt
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.staircase_side_face_of_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:49:49.049021+00:00
-- url     : https://prove2.me/theorems/ed5098ae-f3a3-5884-a27d-08b99a6229be
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: staircase side face of gt
-- statement:
--   Side facet formula when the deleted spatial vertex occurs after the staircase break.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1028-L1041
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1028-L1041

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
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
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
set_option maxRecDepth 100000

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.staircase_side_face_of_gt
    {X : Type} (n : Nat) (sigma : Delta n → X)
    (r : Fin (n + 1)) (h : Fin n) (hrh : h.1 < r.1) :
    (fun x => staircasePrismMap n sigma h.castSucc
      (cofacePoint n (Fin.succ r) x)) = sidePrismMap n sigma r h := by sorry
