-- Prove2me | Theorems.hex_f4.hex_15.Thm_P2M_SphereOddDegree_singularChainSimplicialModule___generator_d0820ea94907
-- name    : P2M_SphereOddDegree_singularChainSimplicialModule___generator_d0820ea94907
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:45:06.288494+00:00
-- url     : https://prove2.me/theorems/f4150be3-cc75-50fb-afdb-752481726d88
-- title:
--   P2 M Sphere Odd Degree singular Chain Simplicial Module   generator d0820ea94907: P2 M Sphere Odd Degree singular Chain Simplicial Module   generator d0820ea94907
-- statement:
--   The simplicial face map `δ i` of the singular chain simplicial module sends
--   the basis generator at a simplex `σ` to the basis generator at its `i`-th
--   boundary face `d_i σ = faceSimplex Z n i σ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L80-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L80-L86

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem P2M_SphereOddDegree_singularChainSimplicialModule___generator_d0820ea94907 (R : Type) [CommRing R] (Z : TopCat.{0})
    (n : ℕ) (i : Fin (n + 2)) (σ : singularSimplices Z (n + 1)) :
    ((singularChainSimplicialModule R Z).δ i).hom
      ((Limits.Sigma.ι (fun (_ : singularSimplices Z (n + 1)) => ModuleCat.of R R) σ).hom (1 : R))
    = (Limits.Sigma.ι (fun (_ : singularSimplices Z n) => ModuleCat.of R R)
        (faceSimplex Z n i σ)).hom (1 : R) := by sorry

alias «SphereOddDegree».«singularChainSimplicialModule_δ_generator» := P2M_SphereOddDegree_singularChainSimplicialModule___generator_d0820ea94907
