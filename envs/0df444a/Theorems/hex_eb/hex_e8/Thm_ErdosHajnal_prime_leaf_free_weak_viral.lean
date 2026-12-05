-- Prove2me | Theorems.hex_eb.hex_e8.Thm_ErdosHajnal_prime_leaf_free_weak_viral
-- name    : ErdosHajnal.prime_leaf_free_weak_viral
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-05T11:37:46.953875+00:00
-- url     : https://prove2.me/theorems/ebe8e7c1-49f3-5aa1-b68f-d51af627e47f
-- title:
--   Weak virality of the leaf-free core of the prime Erdős–Hajnal problem
-- statement:
--   **Weak virality of the leaf-free core of the prime Erdős–Hajnal problem.**
--
--   Let $G$ be a finite simple graph that is **prime**: every module of $G$ is empty, all of $V(G)$, or a singleton. Suppose that $|V(G)|\ge 7$ and that neither $G$ nor its complement $G^{\mathsf c}$ has a vertex of degree one. Then $G$ is **weakly viral**: there is an integer $d\ge 1$ such that for every $\varepsilon\in(0,\tfrac12)$ and every finite graph $X$ with at most $(\varepsilon^d\,|X|)^{|G|}$ induced copies of $G$, there is a vertex subset $S\subseteq V(X)$ with
--   $$
--   |S|\ \ge\ \varepsilon^d\,|X|
--   $$
--   such that $G[S]$ or its complement has at most $\varepsilon\binom{|S|}{2}$ edges.
--
--   This is the open core of the prime Erdős–Hajnal problem expressed in the weak viral language of Nguyen–Scott–Seymour, *Induced subgraph density. IV. New graphs with the Erdős–Hajnal property* (arXiv:2307.06455), Section 4. The leaf-free hypothesis is exactly the case not reached by the leaf reduction of that paper: the NSS induction removes a degree-one vertex at every prime step, and a prime graph with no degree-one vertex in the graph or its complement has no such reduction. The weak viral formulation is the quantitative statement that the iterative-sparsification method is designed to prove; it controls the average degree of a large induced subgraph rather than its maximum degree.
--
--   For a prime graph on at least three vertices the leaf-free hypothesis is equivalent to $2\le\deg(v)\le |V|-3$ for every vertex, because primeness excludes isolated and universal vertices and a degree-one vertex in the complement is a vertex of degree $|V|-2$. The statement is a reformulation of the target theorem: weak virality is equivalent to virality by Lemma 4.1 of the same paper, and virality is equivalent to the Erdős–Hajnal property by Bucić–Fox–Pham. Its value is that it isolates the missing structural lemma in the blockade/average-degree language used by the iterative-sparsification proof.
--
--   **Formalization Note** `ErdosHajnal.IsPrimeGraph G` is primeness, `ErdosHajnal.WeakViral G` is weak virality, and `Gᶜ` is the complement. The hypotheses `hl` and `hlc` say that $G$ and $G^{\mathsf c}$ have no vertex of degree one.
-- source:
--   The statement is the leaf-free core of the prime Erdős–Hajnal problem (T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the AMS (2026), arXiv:2307.06455, Theorem 1.7; T. Nguyen, A. Scott, P. Seymour, Erdős–Hajnal conjecture beyond five-vertex graphs, arXiv:2606.06258, Corollary 1.8) expressed in the weak viral formulation of arXiv:2307.06455, Section 4 and Lemma 4.1. The leaf-free hypothesis is the complement of the buildability hypothesis of Theorem 1.3 of arXiv:2307.06455.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_36.hex_9c.Def_ErdosHajnal_WeakViral

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem prime_leaf_free_weak_viral {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : IsPrimeGraph G) (h7 : 7 ≤ Fintype.card V)
    (hl : ¬ ∃ v : V, ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w)
    (hlc : ¬ ∃ v : V, ∃ w : V, Gᶜ.Adj v w ∧ ∀ u : V, Gᶜ.Adj v u → u = w) :
    WeakViral G := by
  sorry

end ErdosHajnal
