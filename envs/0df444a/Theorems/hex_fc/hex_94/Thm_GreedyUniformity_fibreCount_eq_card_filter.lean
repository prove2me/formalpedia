-- Prove2me | Theorems.hex_fc.hex_94.Thm_GreedyUniformity_fibreCount_eq_card_filter
-- name    : GreedyUniformity.fibreCount_eq_card_filter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:46:00.651277+00:00
-- url     : https://prove2.me/theorems/fc946ba3-fa67-59a8-a9ea-a9f850581385
-- title:
--   Greedy Uniformity: fibre Count eq card filter
-- statement:
--   The Greedy Uniformity construction uses the fibre Count eq card filter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L116-L119
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L116-L119

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.fibreCount_eq_card_filter (G : SimpleGraph V) (I : Finset V) :
    fibreCount G I =
      ((vertexOrders (V := V)).filter fun l => greedyOutput G l = I).card := by sorry
