-- Prove2me | Theorems.hex_ff.hex_02.Thm_GreedyUniformity_greedyScan_subset
-- name    : GreedyUniformity.greedyScan_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:45:39.39761+00:00
-- url     : https://prove2.me/theorems/ff02d0ae-bb5c-536b-a9d6-6af8e469d921
-- title:
--   Greedy Uniformity: greedy Scan subset
-- statement:
--   The Greedy Uniformity construction uses the greedy Scan subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L24-L31
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L24-L31

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.greedyScan_subset (I : Finset V) (l : List V) : I ⊆ greedyScan G I l := by sorry
