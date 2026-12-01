-- Prove2me | Theorems.hex_ed.hex_3e.Thm_GreedyUniformity_exists_firstOfThree_not_selecting
-- name    : GreedyUniformity.exists_firstOfThree_not_selecting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:57:00.356339+00:00
-- url     : https://prove2.me/theorems/ed3e0bf4-45a6-529c-93cd-b3694b371cd6
-- title:
--   Greedy Uniformity: exists first Of Three not selecting
-- statement:
--   The Greedy Uniformity construction uses the exists first Of Three not selecting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean#L53-L112
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean#L53-L112

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.exists_firstOfThree_not_selecting
    {y z x₁ x₂ : V} (hyz : G.Adj y z)
    (hx₁ : x₁ ∈ pendantLeaves G y z)
    (hx₂ : x₂ ∈ pendantLeaves G y z) :
    ∃ l ∈ firstOfThreeOrders y x₁ x₂, l ∉ ordersSelecting G y := by sorry
