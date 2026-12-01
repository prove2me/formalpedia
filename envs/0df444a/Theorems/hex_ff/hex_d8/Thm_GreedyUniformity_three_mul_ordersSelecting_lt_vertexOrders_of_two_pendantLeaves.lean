-- Prove2me | Theorems.hex_ff.hex_d8.Thm_GreedyUniformity_three_mul_ordersSelecting_lt_vertexOrders_of_two_pendantLeaves
-- name    : GreedyUniformity.three_mul_ordersSelecting_lt_vertexOrders_of_two_pendantLeaves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:57:00.382136+00:00
-- url     : https://prove2.me/theorems/ffd81465-a4d5-5a63-a3a5-ca52156a5e4b
-- title:
--   Greedy Uniformity: three mul orders Selecting lt vertex Orders of two pendant Leaves
-- statement:
--   The Greedy Uniformity construction uses the three mul orders Selecting lt vertex Orders of two pendant Leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean#L129-L150
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean#L129-L150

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

theorem GreedyUniformity.three_mul_ordersSelecting_lt_vertexOrders_of_two_pendantLeaves
    {y z x₁ x₂ : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx₁ : x₁ ∈ pendantLeaves G y z)
    (hx₂ : x₂ ∈ pendantLeaves G y z)
    (hxne : x₁ ≠ x₂) :
    3 * (ordersSelecting G y).card < (vertexOrders (V := V)).card := by sorry
