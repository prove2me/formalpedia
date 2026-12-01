-- Prove2me | Theorems.hex_eb.hex_68.Thm_GreedyUniformity_mixedSpiderNoncenterSet_independent
-- name    : GreedyUniformity.mixedSpiderNoncenterSet_independent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:05:37.575211+00:00
-- url     : https://prove2.me/theorems/eb687bdd-a081-583f-9d74-409384e4b96f
-- title:
--   Greedy Uniformity: mixed Spider Noncenter Set independent
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Noncenter Set independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L91-L95
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L91-L95

module
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderNoncenterSet_independent (S : Finset (Fin k)) :
    IsIndependent (mixedSpider k l) (mixedSpiderNoncenterSet (l := l) S) := by sorry
