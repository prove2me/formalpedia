-- Prove2me | Theorems.hex_ec.hex_1a.Thm_GreedyUniformity_greedyScan_take_eq_inter
-- name    : GreedyUniformity.greedyScan_take_eq_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:23.607026+00:00
-- url     : https://prove2.me/theorems/ec1a0790-bb55-5971-a63c-a26f2d53585a
-- title:
--   Greedy Uniformity: greedy Scan take eq inter
-- statement:
--   The Greedy Uniformity construction uses the greedy Scan take eq inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L132-L180
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L132-L180

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.greedyScan_take_eq_inter (l : List V) (I : Finset V)
    (hl : l.Nodup) (hI : IsIndependent G I)
    (hcert : ∀ ⦃w⦄, w ∉ I → ∃ u ∈ I, G.Adj u w ∧ Precedes l u w)
    (n : ℕ) :
    greedyScan G ∅ (l.take n) = I ∩ (l.take n).toFinset := by sorry
