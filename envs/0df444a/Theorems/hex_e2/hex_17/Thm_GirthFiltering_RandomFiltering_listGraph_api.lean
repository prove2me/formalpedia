-- Prove2me | Theorems.hex_e2.hex_17.Thm_GirthFiltering_RandomFiltering_listGraph_api
-- name    : GirthFiltering.RandomFiltering.listGraph_api
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:16.8718+00:00
-- url     : https://prove2.me/theorems/e217d638-8ed6-4e32-b590-1adf1e9c6f08
-- title:
--   Basic cycle and threshold facts for list multigraphs
-- statement:
--   Basic facts about list multigraphs of edge records $L=(e_0,\dots,e_{m-1})$.
--
--   1. **Closed walks contain cycles.** If $W$ is a closed walk in $L$ in which the position $i$ occurs exactly once, then $L$ has a cycle through position $i$ all of whose positions occur in $W$.
--   2. **Cycle records form a sub-multiset.** The records of a cycle form a sub-multiset of $L$.
--   3. **Transfer along sub-multisets.** If $f$ changes records without changing endpoints and $f(L_1)$ is a sub-multiset of $L_2$, then every cycle $C$ of $L_1$ yields a cycle $C'$ of $L_2$ whose records are exactly the images under $f$ of the records of $C$.
--   4. **Threshold characterization.** For every real $t$,
--   $$t\le\tau(L)\iff \{e\in L: X(e)\ge t\}\text{ is cyclic}.$$
--   5. **Attainment.** $\tau(L)$ is $-\infty$ or the label of some record of $L$.
--   6. **Cyclicity.** $L$ is cyclic if and only if $\tau(L)\ne-\infty$.
--
--   Here $\tau(L)$ is the largest cycle bottleneck of the labels $X$. These facts are the common toolkit behind the correctness of the threshold program and the cycle-counting argument in the proof of Theorem 3.1.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 2, Algorithm 2 (p. 5) and Section 3.1 (pp. 5-6)

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem listGraph_api :
    (∀ (L : List ActiveEdge) (a : ℕ) (ts : List (Fin L.length × Bool)) (i : Fin L.length),
      IsListWalk L a ts a → (ts.map Prod.fst).count i = 1 →
      ∃ C : ListCycle L, (∃ j, C.edge j = i) ∧ ∀ j, C.edge j ∈ ts.map Prod.fst) ∧
    (∀ (L : List ActiveEdge) (C : ListCycle L), (cycleEdges C).Subperm L) ∧
    (∀ (L₁ L₂ : List ActiveEdge) (f : ActiveEdge → ActiveEdge),
      (∀ e, (f e).u = e.u ∧ (f e).v = e.v) → (L₁.map f).Subperm L₂ →
      ∀ C : ListCycle L₁, ∃ C' : ListCycle L₂, cycleEdges C' = (cycleEdges C).map f) ∧
    (∀ (L : List ActiveEdge) (t : ℝ),
      (t : EReal) ≤ listThreshold L ↔ ListCyclic (L.filter (fun e => decide (t ≤ e.label)))) ∧
    (∀ L : List ActiveEdge, listThreshold L = ⊥ ∨ ∃ e ∈ L, listThreshold L = (e.label : EReal)) ∧
    (∀ L : List ActiveEdge, ListCyclic L ↔ listThreshold L ≠ ⊥) := by sorry

end GirthFiltering.RandomFiltering
