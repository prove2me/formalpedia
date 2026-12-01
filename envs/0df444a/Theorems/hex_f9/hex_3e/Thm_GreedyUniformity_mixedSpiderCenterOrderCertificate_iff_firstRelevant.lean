-- Prove2me | Theorems.hex_f9.hex_3e.Thm_GreedyUniformity_mixedSpiderCenterOrderCertificate_iff_firstRelevant
-- name    : GreedyUniformity.mixedSpiderCenterOrderCertificate_iff_firstRelevant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:54.633694+00:00
-- url     : https://prove2.me/theorems/f93ed714-ddf0-5fad-8b79-39ad944bb5f2
-- title:
--   Greedy Uniformity: mixed Spider Center Order Certificate iff first Relevant
-- statement:
--   Under a fixed arm pattern, the centre certificate is exactly the
--   corresponding centre-first exceptional condition.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L157-L188
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L157-L188

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderCenterOrderCertificate_iff_firstRelevant
    (S : Finset (Fin k)) {order : List (MixedSpiderVertex k l)}
    (horder : IsVertexOrder order)
    (hpat : mixedSpiderArmPattern order = S) :
    MixedSpiderCenterOrderCertificate order ↔
      firstInFinset (mixedSpiderRelevant (l := l) S)
        (mixedSpiderRelevant_nonempty S) order = center := by sorry
