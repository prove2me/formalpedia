-- Prove2me | Theorems.hex_ff.hex_b0.Thm_SphereOddDegree_AffineBarycentricSubdivision_boundary_barycentricSubdivision_apply
-- name    : SphereOddDegree.AffineBarycentricSubdivision.boundary_barycentricSubdivision_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:40:36.256271+00:00
-- url     : https://prove2.me/theorems/ffb072a3-b7b6-5d92-b876-849760a7db4e
-- title:
--   Affine Barycentric Subdivision: boundary barycentric Subdivision apply
-- statement:
--   **Pointwise boundary commutation.** For every singular chain `c`,
--   ```text
--   ∂ (sd c) = sd (∂ c).
--   ```
--   This is the element-level form of
--   `barycentricSubdivisionLinearMap_commutes_boundary`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryChainMap.lean#L93-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryChainMap.lean#L93-L104

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Mathlib
import Definitions.hex_42.hex_ae.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryChainMap
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.boundary_barycentricSubdivision_apply
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (c : singularChainGroup R X (n + 1)) :
    (singularBoundary R X n).hom
        ((barycentricSubdivisionLinearMap R X (n + 1)).hom c)
      =
    (barycentricSubdivisionLinearMap R X n).hom
        ((singularBoundary R X n).hom c) := by sorry
