-- Prove2me | Theorems.hex_ea.hex_ef.Thm_SphereOddDegree_neg_one_pow_zmod2
-- name    : SphereOddDegree.neg_one_pow_zmod2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:00:07.002968+00:00
-- url     : https://prove2.me/theorems/eaefc7e3-59f6-5b9a-b3b0-37f62771043f
-- title:
--   Sphere Odd Degree: neg one pow zmod2
-- statement:
--   Over `ZMod 2`, the coefficient sign `(-1)^k` is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L260-L262
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L260-L262

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.neg_one_pow_zmod2 (k : ℕ) : (-1 : ZMod 2) ^ k = 1 := by sorry
