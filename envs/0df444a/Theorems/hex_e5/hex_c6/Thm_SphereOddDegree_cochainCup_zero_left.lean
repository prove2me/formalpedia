-- Prove2me | Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
-- name    : SphereOddDegree.cochainCup_zero_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:33:31.756354+00:00
-- url     : https://prove2.me/theorems/e5c6f9a1-1dd2-5f05-98da-529396d12c44
-- title:
--   Sphere Odd Degree: cochain Cup zero left
-- statement:
--   The Sphere Odd Degree construction uses the cochain Cup zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L170-L174
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L170-L174

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCup_zero_left {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (ψ : singularCochainGroup R Z q) :
    cochainCup p q (0 : singularCochainGroup R Z p) ψ = 0 := by sorry
