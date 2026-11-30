-- Prove2me | Theorems.hex_e2.hex_b1.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_spatialSide_scaled_boundary
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.spatialSide_scaled_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:58.38062+00:00
-- url     : https://prove2.me/theorems/e2b1c5be-2a02-51a9-867f-3c9b847d6e5e
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: spatial Side scaled boundary
-- statement:
--   The scaled form of the spatial side boundary identity used in the final sum.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L2024-L2055
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L2024-L2055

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.spatialSide_scaled_boundary
    (hp : Nat.Prime (n + 1 + 1)) (N L : Nat) (a : Assignment hp N L)
    (eta : Fin L → Equiv.Perm (Fin (n + 1 + 1))) (h : Fin (n + 1))
    (orbit : PrimeOrbitCycle.TopOrbit hp) :
    (∑ spatial : RefinementWord (n + 1 + 1) N,
      ∑ r : Fin (n + 1 + 1),
        ((PrimeOrbitCycle.orbitCycle hp).coefficient orbit *
          iteratedSign (ZMod (n + 1 + 1)) N spatial) *
        (iteratedSign (ZMod (n + 1 + 1)) L eta *
          (SimplicialChain.faceSign r *
            ((((-1 : ZMod (n + 1 + 1)) ^ h.1)) *
              spatialSideWeight hp N L a eta h
                (iteratedFacetMap n N
                  (ReferenceAffineOrbitCount.topRepr hp orbit).realizationContinuousMap
                  spatial r))))) =
      ((PrimeOrbitCycle.orbitCycle hp).coefficient orbit *
        iteratedSign (ZMod (n + 1 + 1)) L eta *
        ((-1 : ZMod (n + 1 + 1)) ^ h.1)) *
      (∑ j : Fin (n + 1 + 1), SimplicialChain.faceSign j *
        ∑ theta : Fin N → Equiv.Perm (Fin (n + 1)),
          iteratedSign (ZMod (n + 1 + 1)) N theta *
            spatialSideWeight hp N L a eta h
              (iteratedBoundaryMap n N
                (ReferenceAffineOrbitCount.topRepr hp orbit).realizationContinuousMap
                j theta)) := by sorry
