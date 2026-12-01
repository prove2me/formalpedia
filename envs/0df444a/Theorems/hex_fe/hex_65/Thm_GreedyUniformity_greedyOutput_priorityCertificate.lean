-- Prove2me | Theorems.hex_fe.hex_65.Thm_GreedyUniformity_greedyOutput_priorityCertificate
-- name    : GreedyUniformity.greedyOutput_priorityCertificate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:24.067155+00:00
-- url     : https://prove2.me/theorems/fe65e0d9-0e46-5580-9804-82be7746b6cb
-- title:
--   Greedy Uniformity: greedy Output priority Certificate
-- statement:
--   The Greedy Uniformity construction uses the greedy Output priority Certificate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L184-L197
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L184-L197

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.greedyOutput_priorityCertificate (G : SimpleGraph V) {l : List V}
    (hl : IsVertexOrder l) :
    PriorityCertificate G (greedyOutput G l) l := by sorry
