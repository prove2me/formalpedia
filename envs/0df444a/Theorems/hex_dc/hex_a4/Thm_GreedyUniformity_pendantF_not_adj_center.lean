-- Prove2me | Theorems.hex_dc.hex_a4.Thm_GreedyUniformity_pendantF_not_adj_center
-- name    : GreedyUniformity.pendantF_not_adj_center
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:31.56676+00:00
-- url     : https://prove2.me/theorems/dca45c5f-1202-5570-96c4-2aed19b78e4f
-- title:
--   Greedy Uniformity: pendant F not adj center
-- statement:
--   The Greedy Uniformity construction uses the pendant F not adj center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L59-L66
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L59-L66

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.pendantF_not_adj_center {y z w : V}
    (hw : w ∈ pendantF G y z) :
    ¬ G.Adj y w := by sorry
