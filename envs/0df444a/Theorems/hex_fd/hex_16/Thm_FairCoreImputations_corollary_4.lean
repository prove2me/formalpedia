-- Prove2me | Theorems.hex_fd.hex_16.Thm_FairCoreImputations_corollary_4
-- name    : FairCoreImputations.corollary_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:37:59.358482+00:00
-- url     : https://prove2.me/theorems/fd161a62-9de9-5d69-9014-33e0e49edc4b
-- title:
--   Corollary 4 — viable agents are never paid; viable teams are always fairly paid
-- statement:
--   Core imputations treat viable agents like subpar agents and viable teams like essential teams: (1) a viable agent has profit $0$ in every core imputation; (2) a viable team $e=(u,v)\in E$ satisfies $p_u+p_v=w_e$ in every core imputation.
--
--   Differences from the source:
--   - reading: In the presence of degeneracy, … → no degeneracy hypothesis; reason: the qualifier is context: a non-degenerate game has no viable agent or team (Definition 10), so the clauses say nothing more there
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Corollary 4, p. 12 (PDF 13)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Corollary 4,
p. 12 (PDF 13): core imputations treat viable agents like subpar agents (they are never paid)
and viable teams like essential teams (they are always fairly paid).

**Formalization Note.** "In the presence of degeneracy" is context: a non-degenerate game has no
viable agent or team (Definition 10), so both clauses are stated for every game. -/
theorem corollary_4 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) :
    (∀ q, IsViable a q → ∀ p ∈ core a, ¬ IsPaid p q) ∧
    (∀ e ∈ edges a, IsViableEdge a e → ∀ p ∈ core a, IsFairlyPaid a p e) := by sorry

end FairCoreImputations
