-- Prove2me | Theorems.hex_f4.hex_07.Thm_DirectedGlobalMincut_Sampling_rooted_min_cuts_no_crossing_arcs
-- name    : DirectedGlobalMincut.Sampling.rooted_min_cuts_no_crossing_arcs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:05:12.225762+00:00
-- url     : https://prove2.me/theorems/f40714f0-7006-5188-8258-ebcd6336273f
-- title:
--   Intersecting rooted min cuts: arcs between $A\setminus B$ and $B\setminus A$ have weight 0
-- statement:
--   Intersecting rooted minimum cuts have no weighted arcs between their differences.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and nonnegative arc weights $w$. Let $A,B$ be rooted minimum cuts with $A\cap B\ne\emptyset$. Then every arc with tail in $A\setminus B$ and head in $B\setminus A$, or with tail in $B\setminus A$ and head in $A\setminus B$, has weight $0$.
--
--   In particular, if all weights are positive, no arc of $G$ joins $A\setminus B$ and $B\setminus A$ in either direction. This is the structural content of uncrossing. By `rooted_min_cuts_lattice`, $A\cap B$ and $A\cup B$ are again rooted minimum cuts, so the correction term in `in_cut_submodular_identity` must vanish.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (rooted minimum cuts, p. 2); uncrossing of intersecting rooted minimum cuts via the exact submodularity identity; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem rooted_min_cuts_no_crossing_arcs {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A B : Finset (Fin n)) (hA : IsRootedMinimum G w r A) (hB : IsRootedMinimum G w r B)
    (hne : (A ∩ B).Nonempty) :
    ∀ e ∈ G.arcs, ((G.tail e ∈ A \ B ∧ G.head e ∈ B \ A) ∨
      (G.tail e ∈ B \ A ∧ G.head e ∈ A \ B)) → w e = 0 := by sorry

end DirectedGlobalMincut.Sampling
