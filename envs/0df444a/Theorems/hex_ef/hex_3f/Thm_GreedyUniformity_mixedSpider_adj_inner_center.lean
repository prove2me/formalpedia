-- Prove2me | Theorems.hex_ef.hex_3f.Thm_GreedyUniformity_mixedSpider_adj_inner_center
-- name    : GreedyUniformity.mixedSpider_adj_inner_center
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:55:35.653636+00:00
-- url     : https://prove2.me/theorems/ef3f1041-81f8-5da1-8ed5-69a969f9ebec
-- title:
--   Greedy Uniformity: mixed Spider adj inner center
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider adj inner center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L36-L40
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L36-L40

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_adj_inner_center
    {k l : ℕ} (i : Fin k) :
    (mixedSpider k l).Adj (.inner i) .center := by sorry
