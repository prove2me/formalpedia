-- Prove2me | Theorems.hex_dd.hex_8d.Thm_C6BipartiteDomination_corona_core_degree
-- name    : C6BipartiteDomination.corona_core_degree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T22:01:57.571218+00:00
-- url     : https://prove2.me/theorems/dd8dbd81-8847-4832-9e54-23fc30f0ebb1
-- title:
--   C6 Bipartite Domination: corona core degree
-- statement:
--   The C6 Bipartite Domination construction uses the corona core degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/ExtremalResults.lean#L47-L68
-- source:
--   https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/ExtremalResults.lean#L47-L68

import Definitions.hex_16.hex_d6.Def_C6BipartiteDomination_MainResults
import Definitions.hex_ff.hex_04.Def_C6BipartiteDomination_Corona
import Definitions.hex_97.hex_89.Def_C6BipartiteDomination_ExtremalResults
set_option autoImplicit true
open C6BipartiteDomination
open Finset
open Classical

theorem C6BipartiteDomination.corona_core_degree (i : Fin 5) :
    degreeTo coronaGraph Finset.univ (Sum.inl i) = 6 := by sorry
