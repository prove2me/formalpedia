-- Prove2me | Theorems.hex_ee.hex_8d.Thm_GraphIsoTesting_FixedGraph_card_equiv_mapsTo_le
-- name    : GraphIsoTesting.FixedGraph.card_equiv_mapsTo_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:41:14.114552+00:00
-- url     : https://prove2.me/theorems/ee8d2b07-32ba-4d3b-8364-17dc455d8b41
-- title:
--   A uniform bijection maps a $p$-set into a $Q$-set with probability at most $(|Q|/N)^p$
-- statement:
--   Let $\alpha,\beta$ be finite sets, $N=|\beta|$, and let $P\subseteq\alpha$, $Q\subseteq\beta$ with $|P|=p$. Then the number of bijections $\sigma:\alpha\to\beta$ with $\sigma(P)\subseteq Q$ satisfies
--   $$\#\{\sigma:\alpha\xrightarrow{\ \sim\ }\beta \;:\; \sigma(P)\subseteq Q\}\cdot N^{p}\;\le\;|Q|^{p}\cdot N!.$$
--   Equivalently, for a uniformly random bijection, $\Pr[\sigma(P)\subseteq Q]=\frac{(|Q|)_p}{(N)_p}\le\left(\frac{|Q|}{N}\right)^{p}$ (and the count is $0$ when $|\alpha|\neq|\beta|$).
--
--   This is the single-configuration probability estimate in the configuration-model union bound for the existence of sparse matrices whose small row sets are linearly independent (Lemma 2.3).
-- source:
--   Amit Dror, A Linear Lower Bound on Testing Graph Isomorphism in the Bounded-Degree Model, STOC 2027 submission #130, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/130.pdf, pp. 6-7, proof of Lemma 2.3 (configuration-model union bound): 'the partners of the 3s half-edges incident to S form a uniformly distributed 3s-subset', giving the bound binom(6t,3s)/binom(3n,3s)

import Mathlib

namespace GraphIsoTesting.FixedGraph

theorem card_equiv_mapsTo_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (P : Finset α) (Q : Finset β) :
    (Finset.univ.filter fun σ : α ≃ β => ∀ x ∈ P, σ x ∈ Q).card * (Fintype.card β) ^ P.card ≤
      Q.card ^ P.card * (Fintype.card β).factorial := by sorry

end GraphIsoTesting.FixedGraph
