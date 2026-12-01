-- Prove2me | Theorems.hex_de.hex_a7.Thm_GreedyUniformity_map_mixedSpiderArmFlip_twice
-- name    : GreedyUniformity.map_mixedSpiderArmFlip_twice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:54.67626+00:00
-- url     : https://prove2.me/theorems/dea77b5c-2057-5287-88ea-2d35b2e209bd
-- title:
--   Greedy Uniformity: map mixed Spider Arm Flip twice
-- statement:
--   The Greedy Uniformity construction uses the map mixed Spider Arm Flip twice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L176-L180
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L176-L180

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {k l : ℕ}

theorem GreedyUniformity.map_mixedSpiderArmFlip_twice
    (D : Finset (Fin k)) (order : List (MixedSpiderVertex k l)) :
    (order.map (mixedSpiderArmFlip (l := l) D)).map
        (mixedSpiderArmFlip (l := l) D) = order := by sorry
