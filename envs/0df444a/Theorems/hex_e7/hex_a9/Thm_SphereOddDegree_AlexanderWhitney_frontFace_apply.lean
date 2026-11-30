-- Prove2me | Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
-- name    : SphereOddDegree.AlexanderWhitney.frontFace_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:06:31.407816+00:00
-- url     : https://prove2.me/theorems/e7a9383f-f6ab-46ed-9d87-7f28650d8874
-- title:
--   Alexander Whitney: front Face apply
-- statement:
--   The Alexander Whitney construction uses the front Face apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L89-L90
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L89-L90

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.frontFace_apply (p q : ℕ) (i : Fin (p + 1)) :
    ((frontFace p q).toOrderHom i : ℕ) = i.val := by sorry

attribute [defeq] SphereOddDegree.AlexanderWhitney.frontFace_apply
