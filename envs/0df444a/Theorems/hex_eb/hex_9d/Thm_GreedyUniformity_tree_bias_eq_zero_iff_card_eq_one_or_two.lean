-- Prove2me | Theorems.hex_eb.hex_9d.Thm_GreedyUniformity_tree_bias_eq_zero_iff_card_eq_one_or_two
-- name    : GreedyUniformity.tree_bias_eq_zero_iff_card_eq_one_or_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:01:47.752042+00:00
-- url     : https://prove2.me/theorems/eb9d8982-eef1-5ca2-b22a-74c614c675dd
-- title:
--   Greedy Uniformity: tree bias eq zero iff card eq one or two
-- statement:
--   Frozen Theorem A, zero-bias form.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L150-L154
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L150-L154

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.tree_bias_eq_zero_iff_card_eq_one_or_two
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    bias G = 0 ↔ Fintype.card V = 1 ∨ Fintype.card V = 2 := by sorry
