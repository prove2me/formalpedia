-- Prove2me | Theorems.hex_dc.hex_5a.Thm_GreedyUniformity_mixedSpider_not_adj_center_outer
-- name    : GreedyUniformity.mixedSpider_not_adj_center_outer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:56:01.450199+00:00
-- url     : https://prove2.me/theorems/dc5add56-16a1-5866-a2c5-994801c5322d
-- title:
--   Greedy Uniformity: mixed Spider not adj center outer
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider not adj center outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L65-L68
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L65-L68

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_not_adj_center_outer
    {k l : ℕ} (i : Fin k) :
    ¬ (mixedSpider k l).Adj .center (.outer i) := by sorry
