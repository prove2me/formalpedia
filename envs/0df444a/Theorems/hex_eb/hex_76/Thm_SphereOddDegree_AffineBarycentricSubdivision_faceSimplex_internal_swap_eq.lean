-- Prove2me | Theorems.hex_eb.hex_76.Thm_SphereOddDegree_AffineBarycentricSubdivision_faceSimplex_internal_swap_eq
-- name    : SphereOddDegree.AffineBarycentricSubdivision.faceSimplex_internal_swap_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:33:04.814749+00:00
-- url     : https://prove2.me/theorems/eb764f3f-3007-5aea-8e19-d11ef137022b
-- title:
--   Affine Barycentric Subdivision: face Simplex internal swap eq
-- statement:
--   **Internal-face identity at the chain level.** For an internal face index
--   `castSucc i`, the corresponding boundary face of the `π`-subdivision summand
--   equals that of the adjacent-swapped permutation summand.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L150-L165
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L150-L165

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.faceSimplex_internal_swap_eq (X : TopCat.{0}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) (σ : singularSimplices X (n + 1)) :
    AlexanderWhitney.faceSimplex X n (Fin.castSucc i)
        (barycentricSubdivSimplex X (n + 1) π σ)
      = AlexanderWhitney.faceSimplex X n (Fin.castSucc i)
          (barycentricSubdivSimplex X (n + 1)
            ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) σ) := by sorry
