-- Prove2me | Theorems.hex_e0.hex_00.Thm_FairCoreImputations_theorem_4
-- name    : FairCoreImputations.theorem_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:38:46.057419+00:00
-- url     : https://prove2.me/theorems/e000f394-0dd6-581c-8188-ba2d16dcd178
-- title:
--   Theorem 4 — an agent is paid in some core imputation iff it is essential
-- statement:
--   For every agent $q\in U\cup V$: $q$ is paid sometimes (there is a core imputation $p$ with $p_q>0$) if and only if $q$ is essential (matched in every maximum weight matching).
--
--   Differences from the source:
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 4, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 4,
p. 8 (PDF 9): for every agent `q ∈ U ∪ V`, `q` is paid sometimes (positive profit in some core
imputation, Definition 6) if and only if `q` is essential (Definition 5). -/
theorem theorem_4 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (q : U ⊕ V) :
    (∃ p ∈ core a, IsPaid p q) ↔ IsEssential a q := by sorry

end FairCoreImputations
