-- Prove2me | Theorems.hex_df.hex_31.Thm_BipartiteVRM_Competitive_Proof_walk_facts
-- name    : BipartiteVRM.Competitive.Proof.walk_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:06:58.776263+00:00
-- url     : https://prove2.me/theorems/df3111cc-0bd7-4de5-b059-5443320bfbdf
-- title:
--   The optimal path of a free request is the alternating component of M △ M*
-- statement:
--   Let $M$ be a matching between finite request and server sets $R,S$, and let $M^*$ be a perfect matching between $R$ and $S$. For a request $r\in R$ that is free in $M$, let $P$ be the walk that starts at $r$, follows the $M^*$-edge out of each request and the $M$-edge back from each server, and stops at a server free in $M$ (computed with fuel $|R|+1$). Then:
--
--   1. $P$ is a simple path starting at $r$ with at least two vertices, ending at a server $s\in S$ that is free in $M$; every vertex other than $r$ and $s$ is saturated by $M$; its last edge $(p,s)$ belongs to $M^*$ with $p$ on $P$;
--   2. the edges of $P$ lie in $M\triangle M^*$, and $P$ is a directed path in the residual graph of $M$ on any vertex set containing it;
--   3. both endpoints of every edge of $P$ lie on $P$;
--   4. for every $f$ on vertices and every vertex $v$ of $P$,
--   $$|f(r)-f(v)|\le\sum_{(p,q)\in P}|f(p)-f(q)|;$$
--   5. the paths of two different free requests share no edge.
--
--   These are the combinatorial facts behind Lemma 4.2 and Lemma 4.4.
-- source:
--   Tung-Wei Kuo, A Deterministic O(log m)-Competitive Algorithm for Online Minimum Cost Bipartite Matching with Delays, STOC 2027 submission #528, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/528.pdf, §4.2 (p. 10), definition of the optimal path P*_r(t) and Lemma 4.2

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open Classical MeasureTheory

namespace BipartiteVRM.Competitive.Proof

theorem walk_facts (R S : Finset ℕ) (M Mstar : Matching)
    (hM : IsMatching R S M) (hMs : IsMatching R S Mstar)
    (hR : Mstar.image Prod.fst = R) (hS : Mstar.image Prod.snd = S)
    (r : ℕ) (hr : r ∈ R) (hfree : ¬ saturated M (.inl r)) :
    (optimalWalk M Mstar (R.card + 1) r).Nodup ∧
    (optimalWalk M Mstar (R.card + 1) r).head? = some (.inl r) ∧
    2 ≤ (optimalWalk M Mstar (R.card + 1) r).length ∧
    (∃ s, (optimalWalk M Mstar (R.card + 1) r).getLast? = some (.inr s) ∧
      terminal (optimalWalk M Mstar (R.card + 1) r) = some s ∧ s ∈ S ∧
      ¬ saturated M (.inr s) ∧
      (∀ v ∈ optimalWalk M Mstar (R.card + 1) r, v = .inl r ∨ v = .inr s ∨ saturated M v) ∧
      ∃ p, lastEdge (optimalWalk M Mstar (R.card + 1) r) = some (p, s) ∧ (p, s) ∈ Mstar ∧
        (Sum.inl p : Vertex) ∈ optimalWalk M Mstar (R.card + 1) r) ∧
    pathEdges (optimalWalk M Mstar (R.card + 1) r) ⊆ (M \ Mstar) ∪ (Mstar \ M) ∧
    (∀ A : Finset Vertex, (∀ v ∈ optimalWalk M Mstar (R.card + 1) r, v ∈ A) →
      (optimalWalk M Mstar (R.card + 1) r).IsChain (residualArc A M)) ∧
    (∀ e ∈ pathEdges (optimalWalk M Mstar (R.card + 1) r),
      (Sum.inl e.1 : Vertex) ∈ optimalWalk M Mstar (R.card + 1) r ∧
      (Sum.inr e.2 : Vertex) ∈ optimalWalk M Mstar (R.card + 1) r) ∧
    (∀ f : Vertex → ℝ, ∀ v ∈ optimalWalk M Mstar (R.card + 1) r,
      |f (.inl r) - f v| ≤
        ∑ e ∈ pathEdges (optimalWalk M Mstar (R.card + 1) r), |f (.inl e.1) - f (.inr e.2)|) ∧
    (∀ r' ∈ R, ¬ saturated M (.inl r') → r' ≠ r →
      Disjoint (pathEdges (optimalWalk M Mstar (R.card + 1) r))
        (pathEdges (optimalWalk M Mstar (R.card + 1) r'))) := by sorry

end BipartiteVRM.Competitive.Proof
