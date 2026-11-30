-- Prove2me | Theorems.hex_e3.hex_80.Thm_SphereOddDegree_AffineBarycentricSubdivision_faceSimplex_continuousMap
-- name    : SphereOddDegree.AffineBarycentricSubdivision.faceSimplex_continuousMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:20:35.07474+00:00
-- url     : https://prove2.me/theorems/e3801095-6c0d-5cac-8b26-0848d75b3798
-- title:
--   Affine Barycentric Subdivision: face Simplex continuous Map
-- statement:
--   **Face as a continuous map.** The `k`-th boundary face of a singular simplex
--   is, under `toSSetObjEquiv`, the precomposition with the topological coface
--   `cofaceTop n k`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L120-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L120-L127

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

theorem SphereOddDegree.AffineBarycentricSubdivision.faceSimplex_continuousMap (X : TopCat.{0}) (n : ℕ) (k : Fin (n + 2))
    (σ : singularSimplices X (n + 1)) :
    singularSimplexAsContinuousMap X n (AlexanderWhitney.faceSimplex X n k σ)
      = (singularSimplexAsContinuousMap X (n + 1) σ).comp (cofaceTop n k) := by sorry
