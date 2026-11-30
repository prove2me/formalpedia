-- Prove2me | Theorems.hex_e5.hex_0e.Thm_GirthFiltering_RandomFiltering_contract_cyclic_iff
-- name    : GirthFiltering.RandomFiltering.contract_cyclic_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:01.209469+00:00
-- url     : https://prove2.me/theorems/e50e77bb-6263-5c1d-8b84-5a581b79b70b
-- title:
--   Contracting a forest preserves cyclicity
-- statement:
--   Let $Z$ and $P$ be list multigraphs on natural-number vertex IDs, and suppose that $Z$ is a forest (contains no cycle). Let $\varphi:\mathbb N\to\mathbb N$ identify exactly the vertices connected in $Z$:
--   $$\varphi(x)=\varphi(y)\iff x\text{ and }y\text{ are joined by a path in }Z.$$
--   Then the union $Z\cup P$ contains a cycle if and only if the contracted multigraph $\varphi(P)$, obtained by renaming both endpoints of every record of $P$ through $\varphi$ (keeping loops and parallel records), contains a cycle.
--
--   This is the correctness of the contraction step of Algorithm 2, and also of the paper's preprocessing that contracts a zero-weight forest.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 2, p. 4 (contraction of the components of $H_M$) and Algorithm 2 line 18 (p. 5)

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem contract_cyclic_iff (Z P : List ActiveEdge) (φ : ℕ → ℕ)
    (hZ : ¬ ListCyclic Z)
    (hφ : ∀ x y, φ x = φ y ↔ Relation.ReflTransGen (listAdj Z) x y) :
    ListCyclic (Z ++ P) ↔ ListCyclic (P.map (relabel φ)) := by sorry

end GirthFiltering.RandomFiltering
