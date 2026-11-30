-- Prove2me | Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
-- name    : SphereOddDegree.cochainEval_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:32:12.479744+00:00
-- url     : https://prove2.me/theorems/fed92cbf-73cb-486b-9562-84d8b9675c93
-- title:
--   Sphere Odd Degree: cochain Eval smul
-- statement:
--   The Sphere Odd Degree construction uses the cochain Eval smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L99-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L99-L101

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainEval_smul {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (s : R) (φ : singularCochainGroup R Z p) (τ : singularSimplices Z p) :
    cochainEval p (s • φ) τ = s * cochainEval p φ τ := by sorry

attribute [defeq] SphereOddDegree.cochainEval_smul
