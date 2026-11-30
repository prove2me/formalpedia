-- Prove2me | Theorems.hex_f7.hex_3c.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_ge_cut_of_mem_prefix
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_ge_cut_of_mem_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:53.946273+00:00
-- url     : https://prove2.me/theorems/f73cfa7b-cb68-57eb-bfe6-01a15e41bdad
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map ge cut of mem prefix
-- statement:
--   At a positive cut, every vertex in the prefix has coordinate at least the cut coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L229-L236
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L229-L236

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_ge_cut_of_mem_prefix
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r j : Fin (n + 1))
    (hj : j ∈ prefixSet n pi r) :
    affineSubdivMap n pi x (pi r) <= affineSubdivMap n pi x j := by sorry
