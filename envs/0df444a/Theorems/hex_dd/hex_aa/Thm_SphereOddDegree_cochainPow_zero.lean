-- Prove2me | Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
-- name    : SphereOddDegree.cochainPow_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:42:35.311476+00:00
-- url     : https://prove2.me/theorems/ddaabdf5-785f-41a8-955a-44a40bea1768
-- title:
--   Sphere Odd Degree: cochain Pow zero
-- statement:
--   The Sphere Odd Degree construction uses the cochain Pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L271-L273
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L271-L273

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainPow_zero {R : Type} [CommRing R] {Z : TopCat.{0}}
    (φ : singularCochainGroup R Z 1) :
    cochainPow φ 0 = cochainOne := by sorry

attribute [defeq] SphereOddDegree.cochainPow_zero
