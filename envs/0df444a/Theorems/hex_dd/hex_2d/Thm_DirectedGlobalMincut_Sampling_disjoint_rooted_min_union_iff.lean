-- Prove2me | Theorems.hex_dd.hex_2d.Thm_DirectedGlobalMincut_Sampling_disjoint_rooted_min_union_iff
-- name    : DirectedGlobalMincut.Sampling.disjoint_rooted_min_union_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:29:29.354432+00:00
-- url     : https://prove2.me/theorems/dd2d69eb-3c49-5782-bde1-a6c451cb8cdf
-- title:
--   Disjoint rooted min cuts: $A\cup B$ minimum $\iff \lambda\le w(E(A,B))+w(E(B,A))$
-- statement:
--   The union of two disjoint rooted minimum cuts is a rooted minimum cut exactly when the arcs between them weigh at least $\lambda$.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and real arc weights $w$, and let $A,B$ be disjoint rooted minimum cuts. Both have the same weight $\lambda=w(\delta^-(A))=w(\delta^-(B))$. Then
--   $$A\cup B\ \text{is a rooted minimum cut}\iff\lambda\le w\bigl(E(A,B)\bigr)+w\bigl(E(B,A)\bigr),$$
--   where $E(X,Y)$ is the set of arcs with tail in $X$ and head in $Y$.
--
--   By `in_cut_disjoint_union`, $w(\delta^-(A\cup B))=2\lambda-w(E(A,B))-w(E(B,A))$. Unlike intersecting rooted minimum cuts (`rooted_min_cuts_lattice`), disjoint ones need not have a minimum union. Their union is minimum exactly when enough weight runs between them. For example, in the out-star of `minimal_rooted_min_cuts_sharp` no arcs join two leaves, so no union of two minimal cuts is minimum.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (rooted minimum cuts, p. 2); when the union of two disjoint rooted minimum cuts is again a rooted minimum cut; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem disjoint_rooted_min_union_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (A B : Finset (Fin n)) (hA : IsRootedMinimum G w r A) (hB : IsRootedMinimum G w r B)
    (hAB : Disjoint A B) :
    IsRootedMinimum G w r (A ∪ B) ↔
      cutWeight G w A ≤ ∑ e ∈ G.arcs.filter (fun e => (G.tail e ∈ A ∧ G.head e ∈ B) ∨
        (G.tail e ∈ B ∧ G.head e ∈ A)), w e := by sorry

end DirectedGlobalMincut.Sampling
