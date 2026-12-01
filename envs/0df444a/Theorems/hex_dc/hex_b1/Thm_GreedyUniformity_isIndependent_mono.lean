-- Prove2me | Theorems.hex_dc.hex_b1.Thm_GreedyUniformity_isIndependent_mono
-- name    : GreedyUniformity.isIndependent_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:03.218985+00:00
-- url     : https://prove2.me/theorems/dcb17d6b-5551-5fb7-92e7-055b7bfb2afe
-- title:
--   Greedy Uniformity: is Independent mono
-- statement:
--   The Greedy Uniformity construction uses the is Independent mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean#L24-L28
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean#L24-L28

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.isIndependent_mono (G : SimpleGraph V) {I J : Finset V}
    (hI : IsIndependent G I) (hJI : J ⊆ I) :
    IsIndependent G J := by sorry
