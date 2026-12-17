-- Prove2me | Theorems.hex_ff.hex_58.Thm_FairCoreImputations_theorem_6
-- name    : FairCoreImputations.theorem_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:46:19.692379+00:00
-- url     : https://prove2.me/theorems/ff58f557-e3d2-57eb-9f42-6f37e792eeae
-- title:
--   Theorem 6 — for every k ≥ 1 the nucleolus of G_k is not leximin, not leximax and not min-spread (corrected: leximax = smallest)
-- statement:
--   For every $k\ge 1$, let $G_k$ be the game of Figure 2 ($w(u_1,v_1)=70$, $w(u_1,v_2)=110$, $w(u_2,v_2)=100$) plus $k$ vertex-disjoint edges of weight $60$. Then $G_k$ has a nucleolus (Definition 13), and every nucleolus of $G_k$ is neither a leximin, nor a leximax, nor a min-spread core imputation. The games $G_1,G_2,\dots$ form the infinite family of the theorem.
--
--   Differences from the source:
--   - reading: there is an infinite family of assignment games → the explicit family G_k, k ≥ 1, of the proof, with existence of the nucleolus; reason: implies the existential statement; the nucleolus is asserted to exist because the theorem speaks of 'the imputation given by the nucleolus'
--   - correction: Definition 13: p : V → R+ and the 2^|V| − 2 coalitions → imputations of N = U ⊕ V and the coalitions ∅ ⊂ S ⊂ N; reason: notation slip: V (the right side) stands for the agent set N of the cooperative game
--   - correction: Definition 11: leximax = lexicographically largest → lexicographically smallest; reason: typo, fixed by the introduction (PDF 2) and Examples 1 and 3
--   - encoding: vertices u1, u2, v1, v2 and the added matching → Fin (k+2) on each side; u1 = v1 = 0, u2 = v2 = 1, added edges (t, t) for 2 ≤ t < k+2; reason: a labelling of the vertices
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 6, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_14.hex_05.Def_FairCoreImputations_CoopGame

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 6,
p. 16 (PDF 17): there is an infinite family of assignment games in each of which the imputation
given by the nucleolus does not satisfy any of the three solution concepts for individual level
fairness (leximin, leximax, min-spread).

**Formalization Note.** The family is the one of the proof: for every `k ≥ 1`, `G_k` =
Figure 2's game (`w(u₁,v₁) = 70`, `w(u₁,v₂) = 110`, `w(u₂,v₂) = 100`, read from the page image,
PDF 17) plus `k` disjoint edges of weight `60` (`exampleGame k`). The statement asserts that the
nucleolus of `G_k` (Definition 13, over all nonnegative imputations of the cooperative game
`(U ⊕ V, c)`) exists and that every nucleolus is neither leximin, nor leximax, nor min-spread
(Definitions 11, 12). Distinct `k` give games of distinct sizes, so the family is infinite. -/
theorem theorem_6 (k : ℕ) (hk : 1 ≤ k) :
    (∃ p, IsNucleolus (assignmentCharFn (exampleGame k)) p) ∧
    ∀ p, IsNucleolus (assignmentCharFn (exampleGame k)) p →
      ¬ IsLeximinCore (exampleGame k) (toPayoff p) ∧
      ¬ IsLeximaxCore (exampleGame k) (toPayoff p) ∧
      ¬ IsMinSpreadCore (exampleGame k) (toPayoff p) := by sorry

end FairCoreImputations
