-- Prove2me | Theorems.hex_f7.hex_4b.Thm_GreedyUniformity_isMaximalIndependent_mixedSpider_iff
-- name    : GreedyUniformity.isMaximalIndependent_mixedSpider_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:05:31.811761+00:00
-- url     : https://prove2.me/theorems/f74ba1cf-99cf-5d27-bbd8-5c33650957de
-- title:
--   Greedy Uniformity: is Maximal Independent mixed Spider iff
-- statement:
--   Structural classification of every maximal independent set of T_{k,l}.
--   The hypothesis l>0 is exactly the frozen mixed-spider regime.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L145-L203
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L145-L203

module
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.isMaximalIndependent_mixedSpider_iff
    (hl : 0 < l) (I : Finset (MixedSpiderVertex k l)) :
    IsMaximalIndependent (mixedSpider k l) I ↔
      I = mixedSpiderCenterSet k l ∨
        ∃ S : Finset (Fin k), I = mixedSpiderNoncenterSet (l := l) S := by sorry
