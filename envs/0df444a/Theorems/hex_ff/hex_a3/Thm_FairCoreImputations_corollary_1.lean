-- Prove2me | Theorems.hex_ff.hex_a3.Thm_FairCoreImputations_corollary_1
-- name    : FairCoreImputations.corollary_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:37:36.330568+00:00
-- url     : https://prove2.me/theorems/ffa36a5e-398f-595b-96b8-58f74d618e0f
-- title:
--   Corollary 1 — essential agents exist and receive the whole worth (corrected: E ≠ ∅ for existence)
-- statement:
--   (1) If $E\neq\emptyset$, the set of essential agents is non-empty. (2) In every core imputation the entire worth $c(U\cup V)$ is distributed among the essential agents: their profits sum to it. (3) Each essential agent is paid in some core imputation.
--
--   Differences from the source:
--   - correction: the set of essential agents is non-empty (no hypothesis) → (edges a).Nonempty → ∃ an essential agent, attached to clause (1) only; reason: the paper's argument (p. 9, PDF 10: 'the weight of each edge is positive, so is the worth of the game') presumes an edge; counterexample: the edgeless game, whose only maximum weight matching is empty, has no essential agent; excluded case: E = ∅ for clause (1) only
--   - encoding: the sum over essential agents → the sum over any Finset S whose members are exactly the essential agents; reason: avoids a decidability instance; S is the essential set
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Corollary 1, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Corollary 1,
p. 9 (PDF 10): the set of essential agents is non-empty; in every core imputation the entire
worth of the game is distributed among the essential agents; each essential agent is paid in
some core imputation.

**Formalization Note.** The first clause needs `E ≠ ∅` (corrected boundary): the paper derives
it from "the weight of each edge is positive, so is the worth of the game" (p. 9, PDF 10), which
presumes an edge; in the edgeless game the only maximum weight matching is empty and no agent is
essential. The premise is attached to that clause only; the other two clauses are stated for
every game. -/
theorem corollary_1 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) :
    ((edges a).Nonempty → ∃ q, IsEssential a q) ∧
    (∀ p ∈ core a, ∀ S : Finset (U ⊕ V), (∀ q, q ∈ S ↔ IsEssential a q) →
        ∑ q ∈ S, profit p q = worth a Finset.univ Finset.univ) ∧
    (∀ q, IsEssential a q → ∃ p ∈ core a, IsPaid p q) := by sorry

end FairCoreImputations
