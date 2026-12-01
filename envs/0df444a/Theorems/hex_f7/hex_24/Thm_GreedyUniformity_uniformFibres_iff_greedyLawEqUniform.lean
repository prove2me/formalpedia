-- Prove2me | Theorems.hex_f7.hex_24.Thm_GreedyUniformity_uniformFibres_iff_greedyLawEqUniform
-- name    : GreedyUniformity.uniformFibres_iff_greedyLawEqUniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:51:01.951155+00:00
-- url     : https://prove2.me/theorems/f724f046-f80c-50c4-bade-7956c1b45167
-- title:
--   Greedy Uniformity: uniform Fibres iff greedy Law Eq Uniform
-- statement:
--   The Greedy Uniformity construction uses the uniform Fibres iff greedy Law Eq Uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L354-L357
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L354-L357

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.uniformFibres_iff_greedyLawEqUniform (G : SimpleGraph V) :
    UniformFibres G ↔ GreedyLawEqUniform G := by sorry
