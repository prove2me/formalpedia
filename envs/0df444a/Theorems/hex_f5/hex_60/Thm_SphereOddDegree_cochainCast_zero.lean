-- Prove2me | Theorems.hex_f5.hex_60.Thm_SphereOddDegree_cochainCast_zero
-- name    : SphereOddDegree.cochainCast_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:36:53.777247+00:00
-- url     : https://prove2.me/theorems/f560bba8-520d-5d95-bb81-e6240a040dd6
-- title:
--   Sphere Odd Degree: cochain Cast zero
-- statement:
--   The degree cast of the zero cochain is zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L53-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L53-L56

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCast_zero {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ}
    (h : m = m') :
    cochainCast (R := R) (Z := Z) h (0 : singularCochainGroup R Z m) = 0 := by sorry
