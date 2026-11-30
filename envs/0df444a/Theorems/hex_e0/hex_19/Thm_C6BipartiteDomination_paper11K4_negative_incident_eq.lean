-- Prove2me | Theorems.hex_e0.hex_19.Thm_C6BipartiteDomination_paper11K4_negative_incident_eq
-- name    : C6BipartiteDomination.paper11K4_negative_incident_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T21:59:58.700616+00:00
-- url     : https://prove2.me/theorems/e019a790-f3eb-5f65-a282-1db5daf508bb
-- title:
--   C6 Bipartite Domination: paper11 K4 negative incident eq
-- statement:
--   The C6 Bipartite Domination construction uses the paper11 K4 negative incident eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/PaperSection11_2.lean#L409-L449
-- source:
--   https://github.com/shouanrenhechun/Myproofone/blob/1ea9e19dd469cb34f9a5ab28e2bed848682905bd/C6BipartiteDomination/PaperSection11_2.lean#L409-L449

import Definitions.hex_53.hex_d8.Def_C6BipartiteDomination_PaperSection11
import Definitions.hex_90.hex_96.Def_C6BipartiteDomination_PaperSection11_2
set_option autoImplicit true
open C6BipartiteDomination
open Finset BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

theorem C6BipartiteDomination.paper11K4_negative_incident_eq {D : Finset V}
    (hCan : CanonicalTwoLevelOptimum G D)
    (hmax : ∀ v, degreeTo G Finset.univ v ≤ 6) {u : V}
    (hu : u ∈ paper11K4RightVertices G D hCan hmax) :
    paper11NegativeIncidentSupports G D hCan hmax u =
      paper11K4IncidentSupports G D hCan hmax u := by sorry
