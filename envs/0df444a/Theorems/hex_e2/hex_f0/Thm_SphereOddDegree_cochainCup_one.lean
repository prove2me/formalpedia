-- Prove2me | Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
-- name    : SphereOddDegree.cochainCup_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:34:38.171813+00:00
-- url     : https://prove2.me/theorems/e2f098b9-3fac-4013-9ed6-84952664fb62
-- title:
--   Sphere Odd Degree: cochain Cup one
-- statement:
--   **Right unitality.** `φ ⌣ 1 = φ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L254-L259
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L254-L259

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCup_one {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (φ : singularCochainGroup R Z p) :
    cochainCup p 0 φ (cochainOne (R := R) (Z := Z)) = φ := by sorry
