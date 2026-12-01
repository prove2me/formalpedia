-- Prove2me | Theorems.hex_e8.hex_61.Thm_GreedyUniformity_greedyOutput_eq_of_priorityCertificate
-- name    : GreedyUniformity.greedyOutput_eq_of_priorityCertificate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:03.49588+00:00
-- url     : https://prove2.me/theorems/e8616ab0-255c-5b7e-bde3-3b3745d3aa6e
-- title:
--   Greedy Uniformity: greedy Output eq of priority Certificate
-- statement:
--   The Greedy Uniformity construction uses the greedy Output eq of priority Certificate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L199-L217
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L199-L217

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.greedyOutput_eq_of_priorityCertificate (G : SimpleGraph V)
    {I : Finset V} {l : List V}
    (hcert : PriorityCertificate G I l) :
    greedyOutput G l = I := by sorry
