-- Prove2me | Theorems.hex_dc.hex_97.Thm_SphereOddDegree_smallChainsInclusion_boundary_compatible
-- name    : SphereOddDegree.smallChainsInclusion_boundary_compatible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:25:49.007631+00:00
-- url     : https://prove2.me/theorems/dc97a355-27ab-4f69-a7d5-1b25856df637
-- title:
--   Sphere Odd Degree: small Chains Inclusion boundary compatible
-- statement:
--   **Boundary compatibility.** The inclusion commutes with the restricted
--   differential of the small complex and the full singular boundary.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainComplex.lean#L153-L158
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainComplex.lean#L153-L158

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.smallChainsInclusion_boundary_compatible
    {𝒰 : OpenCoverData X} (n : ℕ) (c : smallChainSubmodule R X 𝒰 (n + 1)) :
    ((smallChainsInclusion R X 𝒰).f n).hom ((smallBoundary R X 𝒰 n).hom c)
      = (singularBoundary R X n).hom
          (((smallChainsInclusion R X 𝒰).f (n + 1)).hom c) := by sorry
