-- Prove2me | Theorems.hex_fb.hex_2f.Thm_SphereOddDegree_cochainCup_smul_left
-- name    : SphereOddDegree.cochainCup_smul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:17.074911+00:00
-- url     : https://prove2.me/theorems/fb2fc5e6-481a-4912-b712-c5a1efc376e7
-- title:
--   Sphere Odd Degree: cochain Cup smul left
-- statement:
--   The cup product is `R`-linear in its left argument.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L155-L160
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L155-L160

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCup_smul_left {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (s : R) (φ : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q) :
    cochainCup p q (s • φ) ψ = s • cochainCup p q φ ψ := by sorry
