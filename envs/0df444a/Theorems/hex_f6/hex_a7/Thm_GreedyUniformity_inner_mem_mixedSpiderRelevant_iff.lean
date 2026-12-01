-- Prove2me | Theorems.hex_f6.hex_a7.Thm_GreedyUniformity_inner_mem_mixedSpiderRelevant_iff
-- name    : GreedyUniformity.inner_mem_mixedSpiderRelevant_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:10:36.561311+00:00
-- url     : https://prove2.me/theorems/f6a76279-30e1-5651-b710-663baa4647d2
-- title:
--   Greedy Uniformity: inner mem mixed Spider Relevant iff
-- statement:
--   The Greedy Uniformity construction uses the inner mem mixed Spider Relevant iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean#L50-L78
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean#L50-L78

module
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.inner_mem_mixedSpiderRelevant_iff
    (S : Finset (Fin k)) (i : Fin k) :
    inner i ∈ mixedSpiderRelevant (l := l) S ↔ i ∈ S := by sorry
