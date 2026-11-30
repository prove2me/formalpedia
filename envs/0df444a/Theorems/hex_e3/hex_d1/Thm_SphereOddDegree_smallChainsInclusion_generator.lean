-- Prove2me | Theorems.hex_e3.hex_d1.Thm_SphereOddDegree_smallChainsInclusion_generator
-- name    : SphereOddDegree.smallChainsInclusion_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:22:47.249845+00:00
-- url     : https://prove2.me/theorems/e3d18120-41e0-58d1-9498-522f7f3d2da1
-- title:
--   Sphere Odd Degree: small Chains Inclusion generator
-- statement:
--   The inclusion sends a small generator to the corresponding singular basis
--   chain.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainComplex.lean#L145-L149
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainComplex.lean#L145-L149

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.smallChainsInclusion_generator {𝒰 : OpenCoverData X} {n : ℕ}
    (σ : singularSimplices X n) (hσ : IsSmallSimplex 𝒰 σ) :
    ((smallChainsInclusion R X 𝒰).f n).hom (smallGenerator σ hσ)
      = chainGenerator R X n σ := by sorry
