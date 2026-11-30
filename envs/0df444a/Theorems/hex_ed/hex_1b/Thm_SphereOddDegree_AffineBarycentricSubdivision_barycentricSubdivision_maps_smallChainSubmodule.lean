-- Prove2me | Theorems.hex_ed.hex_1b.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivision_maps_smallChainSubmodule
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivision_maps_smallChainSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:52.668551+00:00
-- url     : https://prove2.me/theorems/ed1baa75-42a9-5f5e-bc09-f16d40382dd2
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision maps small Chain Submodule
-- statement:
--   **One subdivision preserves small chains.** The degree-wise barycentric
--   subdivision maps the small-chain submodule into itself.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L33-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L33-L44

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivision_maps_smallChainSubmodule (R : Type) [CommRing R]
    (𝒰 : OpenCoverData X) (n : ℕ) :
    ∀ c ∈ smallChainSubmodule R X 𝒰 n,
      (barycentricSubdivisionLinearMap R X n).hom c ∈ smallChainSubmodule R X 𝒰 n := by sorry
