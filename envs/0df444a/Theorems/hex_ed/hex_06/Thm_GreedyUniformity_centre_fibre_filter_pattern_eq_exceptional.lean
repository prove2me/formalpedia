-- Prove2me | Theorems.hex_ed.hex_06.Thm_GreedyUniformity_centre_fibre_filter_pattern_eq_exceptional
-- name    : GreedyUniformity.centre_fibre_filter_pattern_eq_exceptional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:12:06.324546+00:00
-- url     : https://prove2.me/theorems/ed062445-a21a-5cff-9d05-cb3fcffb6114
-- title:
--   Greedy Uniformity: centre fibre filter pattern eq exceptional
-- statement:
--   The part of the centre fibre having arm pattern S is exactly the
--   exceptional order set indexed by S.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L254-L284
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L254-L284

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.centre_fibre_filter_pattern_eq_exceptional
    (S : Finset (Fin k)) :
    (fibre (mixedSpider k l) (mixedSpiderCenterSet k l)).filter
        (fun order => mixedSpiderArmPattern order = S) =
      mixedSpiderExceptionalOrders (l := l) S := by sorry
