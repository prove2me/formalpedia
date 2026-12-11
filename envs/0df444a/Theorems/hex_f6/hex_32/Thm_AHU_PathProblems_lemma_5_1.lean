-- Prove2me | Theorems.hex_f6.hex_32.Thm_AHU_PathProblems_lemma_5_1
-- name    : AHU.PathProblems.lemma_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:56.888934+00:00
-- url     : https://prove2.me/theorems/f632c7a1-475f-5e36-9f82-227598b0c931
-- title:
--   Lemma 5.1 — in a spanning tree paths are unique, and adding an edge of $E-T$ creates a unique cycle
-- statement:
--   Let $G=(V,E)$ be a connected undirected graph on a finite vertex set and $S=(V,T)$ a spanning tree for $G$. Then:
--
--   a) for all $v_1,v_2\in V$ there is exactly one path (a walk with no repeated vertex) between $v_1$ and $v_2$ in $S$;
--
--   b) for every edge $e\in E-T$, the graph $S+e$ obtained by adding $e$ to $S$ has a cycle, and all cycles of $S+e$ have the same edge set (a unique cycle results).
--
--   Differences from the source:
--   - encoding: undirected graph G = (V, E), spanning tree S = (V, T) → SimpleGraph V with [Fintype V]; S is H ≤ G with H.IsTree; reason: AHU's graphs are finite, without self-loops or parallel edges
--   - reading: the path between v₁ and v₂ in S is unique → ∃! p : H.Walk v₁ v₂, p.IsPath; reason: path means simple path (otherwise walks can backtrack); existence is part of 'the path'
--   - reading: a unique cycle results → the cycles of H ⊔ {e} (walks u → u with IsCycle) exist and all have the same edge set; reason: a cycle is the same cycle from any start vertex and in either direction, so uniqueness is uniqueness of the edge set
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 5.1, p. 172

import Mathlib
import Definitions.hex_38.hex_62.Def_AHU_PathProblems_SpanningTree

namespace AHU.PathProblems

/-- **Lemma 5.1 (AHU 1974, p. 172).** Let `G = (V, E)` be a connected, undirected graph and
`S = (V, T)` a spanning tree for `G`. Then
a) for all `v₁` and `v₂` in `V`, the path between `v₁` and `v₂` in `S` is unique (it exists, and
   any two paths — walks without repeated vertices — of `S` from `v₁` to `v₂` coincide), and
b) if any edge `e` in `E − T` is added to `S`, a unique cycle results: the graph `S + e` has a
   cycle, and all its cycles have the same edge set. -/
theorem lemma_5_1 {V : Type*} [Fintype V] (G H : SimpleGraph V) (hG : G.Connected)
    (hH : IsSpanningTree G H) :
    (∀ v₁ v₂ : V, ∃! p : H.Walk v₁ v₂, p.IsPath) ∧
    (∀ e ∈ G.edgeSet, e ∉ H.edgeSet →
      ∃! C : Set (Sym2 V), ∃ (u : V) (p : (H ⊔ SimpleGraph.fromEdgeSet {e}).Walk u u),
        p.IsCycle ∧ {x | x ∈ p.edges} = C) := by sorry

end AHU.PathProblems
