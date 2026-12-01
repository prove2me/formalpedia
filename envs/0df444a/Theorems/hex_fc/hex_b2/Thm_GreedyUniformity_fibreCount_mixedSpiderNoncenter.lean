-- Prove2me | Theorems.hex_fc.hex_b2.Thm_GreedyUniformity_fibreCount_mixedSpiderNoncenter
-- name    : GreedyUniformity.fibreCount_mixedSpiderNoncenter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:12:01.147026+00:00
-- url     : https://prove2.me/theorems/fcb2a83d-801d-5752-ba24-7bdb2d5d1abe
-- title:
--   Greedy Uniformity: fibre Count mixed Spider Noncenter
-- statement:
--   The Greedy Uniformity construction uses the fibre Count mixed Spider Noncenter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L242-L250
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L242-L250

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.fibreCount_mixedSpiderNoncenter
    (hl : 0 < l) (S : Finset (Fin k)) :
    fibreCount (mixedSpider k l) (mixedSpiderNoncenterSet (l := l) S) =
      (mixedSpiderOrientationOrders (l := l) S).card -
        (mixedSpiderExceptionalOrders (l := l) S).card := by sorry
