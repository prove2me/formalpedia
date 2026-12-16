-- Prove2me | Theorems.hex_f6.hex_52.Thm_Prove2MeTournamentDominationConnectivity_incident_vertices_connected
-- name    : Prove2MeTournamentDominationConnectivity.incident_vertices_connected
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T03:47:18.446692+00:00
-- url     : https://prove2.me/theorems/f6524577-a331-5148-b119-5bf4a5632dad
-- title:
--   Connectivity of the non-isolated part
-- statement:
--   In every finite tournament, any two vertices that each lie in an inclusion-minimal dominating set are connected by a sequence of vertices with consecutive entries in a common inclusion-minimal dominating set. [Original source](https://doi.org/10.7494/OpMath.2010.30.2.179) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/sonntag-teichert/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/sonntag-teichert/NOVELTY.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/SonntagTeichert.lean)
-- source:
--   Sonntag and Teichert, Domination hypergraphs of certain digraphs, p. 182, https://doi.org/10.7494/OpMath.2010.30.2.179

import Definitions.hex_28.hex_a6.Def_Prove2MeTournamentDominationConnectivity

open Prove2MeTournamentDominationConnectivity

open scoped BigOperators

theorem Prove2MeTournamentDominationConnectivity.incident_vertices_connected (n : ℕ) (A : Fin n → Fin n → Prop) (h : Tournament A) :
    ∀ x y : Fin n,
      (∃ S : Finset (Fin n), MinimalDominating A S ∧ x ∈ S) →
      (∃ T : Finset (Fin n), MinimalDominating A T ∧ y ∈ T) →
      Relation.ReflTransGen (CoOccur A) x y := by sorry
