-- Prove2me | Theorems.hex_e7.hex_15.Thm_AgnosticTNS_Aux_LTD_line_graph_tree_decomposition
-- name    : AgnosticTNS.Aux.LTD.line_graph_tree_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:45:35.841402+00:00
-- url     : https://prove2.me/theorems/e715f173-e3e0-59a6-b1c8-706cb8823848
-- title:
--   Tree decomposition of the line graph from one of $G$: width $\le\Delta(t+1)-1$ (proof of Lemma 5.11)
-- statement:
--   This is the line-graph step used at the end of the proof of Lemma 5.11 (Eq. (5.27)) and in the proof of Corollary 5.8 of Caro–McHugh–Strelchuk, attributed there to Markov–Shi [MS08, Lemma 4.4].
--
--   Let $G=(V,E)$ be a finite simple graph with maximum degree at most $\Delta$. Let $(\mathcal T,(B_t)_{t})$ be a tree decomposition of $G$ of width at most $t$. That is, $\mathcal T$ is a tree on a finite node set and every bag $B_s\subseteq V$ has $|B_s|\le t+1$, with:
--
--   1. every vertex lies in some bag;
--   2. the endpoints of every edge lie together in some bag;
--   3. for every vertex $v$, the nodes whose bags contain $v$ induce a connected subtree of $\mathcal T$.
--
--   Replace every vertex in every bag by its incident edges:
--   $$
--   B'_s=\{\,e\in E:\ e\cap B_s\neq\emptyset\,\}.
--   $$
--   Then $(\mathcal T,(B'_s)_s)$ is a tree decomposition of the line graph $L(G)$:
--
--   1. every edge lies in some bag $B'_s$;
--   2. any two edges sharing an endpoint lie together in some bag $B'_s$;
--   3. for every edge $e$, the nodes $s$ with $e\in B'_s$ induce a connected subtree of $\mathcal T$.
--
--   Moreover $|B'_s|\le\Delta\,(t+1)$, so this decomposition of $L(G)$ has width at most $\Delta(t+1)-1$.
--
--   Together with the Markov–Shi identity between contraction complexity and $\operatorname{tw}(L(G))$, this gives $\operatorname{cc}(G)\le\Delta(G)(\operatorname{tw}(G)+1)-1$ and the copy bound (5.18).
--
--   **Formalization Note** Edges are elements of `Sym2 V` in `G.edgeFinset`. Adjacency in $L(G)$ appears as "share an endpoint" (condition 2 is stated for all pairs, including equal edges). Connectivity of a subtree is connectivity of the induced subgraph of $\mathcal T$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), proof of Lemma 5.11 (last paragraph, Eq. (5.27)), p.45, and proof of Corollary 5.8, p.43; cites Markov–Shi [MS08, Lemma 4.4]

import Mathlib
open Classical

namespace AgnosticTNS.Aux.LTD

theorem line_graph_tree_decomposition {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph ι) (hT : T.IsTree)
    (B : ι → Finset V) (t Δ : ℕ)
    (hcov : ∀ v, ∃ i, v ∈ B i)
    (hedge : ∀ u v, G.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (hconn : ∀ v, (T.induce {i | v ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ t + 1)
    (hdeg : ∀ v, G.degree v ≤ Δ) :
    (∀ e ∈ G.edgeFinset, ∃ i, e ∈ (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e)) ∧
    (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
      ∃ i, e₁ ∈ (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e) ∧
        e₂ ∈ (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e)) ∧
    (∀ e ∈ G.edgeFinset,
      (T.induce {i | e ∈ (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e)}).Connected) ∧
    (∀ i, (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e).card ≤ Δ * (t + 1)) := by sorry

end AgnosticTNS.Aux.LTD
