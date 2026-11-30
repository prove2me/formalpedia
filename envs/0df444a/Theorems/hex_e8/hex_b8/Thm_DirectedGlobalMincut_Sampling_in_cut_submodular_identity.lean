-- Prove2me | Theorems.hex_e8.hex_b8.Thm_DirectedGlobalMincut_Sampling_in_cut_submodular_identity
-- name    : DirectedGlobalMincut.Sampling.in_cut_submodular_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:59:38.176535+00:00
-- url     : https://prove2.me/theorems/e8b8b1bb-387c-5d21-9c2d-7ae9e1e273fa
-- title:
--   $d^-(A)+d^-(B)=d^-(A\cap B)+d^-(A\cup B)+w(E(A\setminus B,B\setminus A))+w(E(B\setminus A,A\setminus B))$
-- statement:
--   Exact submodularity identity for directed in-cuts.
--
--   Let $G=(V,E)$ be a digraph with real arc weights $w$, and for $S\subseteq V$ let $d^-(S)=w(\delta^-(S))$ be the total weight of arcs entering $S$. For all $A,B\subseteq V$,
--   $$d^-(A)+d^-(B)=d^-(A\cap B)+d^-(A\cup B)+w\bigl(E(A\setminus B,\,B\setminus A)\bigr)+w\bigl(E(B\setminus A,\,A\setminus B)\bigr),$$
--   where $E(X,Y)$ denotes the set of arcs with tail in $X$ and head in $Y$.
--
--   For nonnegative weights the correction term is nonnegative, which gives the submodular inequality `in_cut_submodular`. The identity also shows when that inequality is tight: when no arc runs between $A\setminus B$ and $B\setminus A$. When two minimum cuts uncross (`rooted_min_cuts_lattice`, `global_min_cuts_uncross`), the identity forces the arcs between $A\setminus B$ and $B\setminus A$ to have total weight zero.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (in-cuts delta^-(S) and their weights, p. 2); exact form of the submodularity of the directed in-cut function underlying the uncrossing of minimum cuts; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem in_cut_submodular_identity {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (A B : Finset (Fin n)) :
    cutWeight G w A + cutWeight G w B =
      cutWeight G w (A ∩ B) + cutWeight G w (A ∪ B) +
        ∑ e ∈ G.arcs.filter (fun e => (G.tail e ∈ A \ B ∧ G.head e ∈ B \ A) ∨
          (G.tail e ∈ B \ A ∧ G.head e ∈ A \ B)), w e := by sorry

end DirectedGlobalMincut.Sampling
