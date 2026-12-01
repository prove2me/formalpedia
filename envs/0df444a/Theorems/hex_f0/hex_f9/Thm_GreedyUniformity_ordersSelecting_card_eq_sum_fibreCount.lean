-- Prove2me | Theorems.hex_f0.hex_f9.Thm_GreedyUniformity_ordersSelecting_card_eq_sum_fibreCount
-- name    : GreedyUniformity.ordersSelecting_card_eq_sum_fibreCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:55:00.524145+00:00
-- url     : https://prove2.me/theorems/f0f917e5-4906-5137-bd73-40962e7e2a73
-- title:
--   Greedy Uniformity: orders Selecting card eq sum fibre Count
-- statement:
--   The Greedy Uniformity construction uses the orders Selecting card eq sum fibre Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Marginal.lean#L35-L67
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Marginal.lean#L35-L67

module
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.ordersSelecting_card_eq_sum_fibreCount
    (G : SimpleGraph V) (y : V) :
    (ordersSelecting G y).card =
      ∑ I ∈ maximalIndependentSetsContaining G y, fibreCount G I := by sorry
