-- Prove2me | Theorems.hex_e7.hex_0d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_refined_side_eq_spatialSideWeight
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.refined_side_eq_spatialSideWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:42.438208+00:00
-- url     : https://prove2.me/theorems/e70ddd72-9879-5008-b3d7-557d6c5fc4b3
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: refined side eq spatial Side Weight
-- statement:
--   A side simplex of a refined chart is the side weight of its iterated spatial facet.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1939-L1979
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1939-L1979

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
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.topOrbitMemberFintype
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbitFaceWitnessFintype

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.refined_side_eq_spatialSideWeight
    (hp : Nat.Prime (n + 1)) (N L : Nat) (a : Assignment hp N L)
    (orbit : PrimeOrbitCycle.TopOrbit hp)
    (spatial : RefinementWord (n + 1) N)
    (eta : Fin L → Equiv.Perm (Fin (n + 1)))
    (r : Fin (n + 1)) (h : Fin n) :
    let hn : 0 < n := Nat.pos_of_ne_zero (by
      intro hn0
      subst n
      exact Fin.elim0 h)
    let hd : n - 1 + 2 = n + 1 := by omega
    let spatial' : Fin N → Equiv.Perm (Fin (n - 1 + 2)) := fun k =>
      (Equiv.cast (congrArg Fin hd)).trans (spatial k) |>.trans
        (Equiv.cast (congrArg Fin hd.symm))
    let baseSimplex : Delta (n - 1 + 1) → Realization (n + 1) := fun x =>
      (ReferenceAffineOrbitCount.topRepr hp orbit).realizationContinuousMap
        (deltaCast ((Nat.sub_add_cancel hn).trans (Nat.add_sub_cancel n 1).symm) x)
    nonhorizontalMapWeight hp N L a (fun x =>
      sidePrismMap n (RefinedAffineMap.chart hp N (orbit, spatial)) r h
        (affineCompMap n L eta x)) =
      spatialSideWeight hp N L a eta h
        (iteratedFacetMap (n - 1) N baseSimplex spatial'
          (Fin.cast hd.symm r)) := by sorry
