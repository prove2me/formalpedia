-- Prove2me | Theorems.hex_ee.hex_e5.Thm_GreedyUniformity_relevant_card_mul_two_pow_mul_exceptional_card
-- name    : GreedyUniformity.relevant_card_mul_two_pow_mul_exceptional_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:23.779576+00:00
-- url     : https://prove2.me/theorems/eee57267-2a91-519b-8ece-bade29382080
-- title:
--   Greedy Uniformity: relevant card mul two pow mul exceptional card
-- statement:
--   Exact exceptional-order count:
--   (l+2|S|+1) * 2^k * exceptional = all vertex orders.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean#L130-L149
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean#L130-L149

module
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.relevant_card_mul_two_pow_mul_exceptional_card
    (S : Finset (Fin k)) :
    (l + 2 * S.card + 1) *
        (2 ^ k * (mixedSpiderExceptionalOrders (l := l) S).card) =
      (vertexOrders (V := MixedSpiderVertex k l)).card := by sorry
