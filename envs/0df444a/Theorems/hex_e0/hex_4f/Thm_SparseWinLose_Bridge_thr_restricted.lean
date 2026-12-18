-- Prove2me | Theorems.hex_e0.hex_4f.Thm_SparseWinLose_Bridge_thr_restricted
-- name    : SparseWinLose.Bridge.thr_restricted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:58:13.544969+00:00
-- url     : https://prove2.me/theorems/e04f8623-99ea-5bf4-a668-8cc45d65741c
-- title:
--   The threshold-graph game is a restricted bipartite polymatrix game
-- statement:
--   Let $H$ be a directed graph on $\{0,\dots,n_0-1\}$ (self-loops allowed) in which every vertex has in-degree at most two and out-degree at most two, and let $\mathcal P(H)$ be the polymatrix game of the threshold graph $H$ ([definition](p2m:definition/7c2b04f4-c2d9-5e48-b792-5ca54a2f2a49)). Then:
--
--   1. $\mathcal P(H)$ belongs to the restricted class of Definition 5.1 of Batziou–Fearnley–Ghosh–Savani: all payoffs lie in $\{0,1,2\}$, every sub-game matrix is diagonal or anti-diagonal, the interaction graph is bipartite, and every player has in-degree and out-degree at most two;
--   2. there is no interaction between two left players, and none between two right players:
--   $$
--   A^{\ell\ell'}=0\quad\text{and}\quad A^{rr'}=0\qquad\text{for all left players }\ell,\ell'\text{ and right players }r,r'.
--   $$
--
--   Together these are exactly the hypotheses on the game $G$ in the construction of Theorem 2 (Lemmas 2–4), so the threshold-graph game can be fed into the bimatrix construction of the paper.
--
--   **Formalization Note** The degree bounds are stated as cardinalities of the in-neighbour and out-neighbour sets of the adjacency relation `adj`; the bipartition is left players (`Sum.inl`) versus right players (`Sum.inr`).
-- source:
--   New bridge lemma for the mission 'The Complexity of Sparse Win-Lose Bimatrix Games' (arXiv:2602.18380v2, Definition 5.1, pp. 10-11, and the hypotheses of Lemmas 2-4, pp. 12-14); threshold games: Panageas-Shein-Taherijam-Vazirani, arXiv:2610.35848, Definition 2.1, p. 6.

import Mathlib
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_7c.hex_2b.Def_SparseWinLose_ThrBridge

set_option autoImplicit false

namespace SparseWinLose.Bridge
theorem thr_restricted (n0 : ℕ) (adj : Fin n0 → Fin n0 → Bool)
    (hin : ∀ v, (Finset.univ.filter (fun u => adj u v = true)).card ≤ 2)
    (hout : ∀ u, (Finset.univ.filter (fun t => adj u t = true)).card ≤ 2) :
    IsRestricted (thrPoly n0 adj) ∧ (∀ i i', thrPoly n0 adj (Sum.inl i) (Sum.inl i') = 0) ∧
      (∀ j j', thrPoly n0 adj (Sum.inr j) (Sum.inr j') = 0) := by sorry
end SparseWinLose.Bridge
