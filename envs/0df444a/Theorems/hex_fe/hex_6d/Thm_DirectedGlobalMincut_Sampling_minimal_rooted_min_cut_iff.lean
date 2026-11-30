-- Prove2me | Theorems.hex_fe.hex_6d.Thm_DirectedGlobalMincut_Sampling_minimal_rooted_min_cut_iff
-- name    : DirectedGlobalMincut.Sampling.minimal_rooted_min_cut_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:53:10.926915+00:00
-- url     : https://prove2.me/theorems/fe6d9b6a-30a8-5510-9609-c8fb1fa7e799
-- title:
--   Minimal rooted min cut $\iff$ smallest rooted min cut through each of its vertices
-- statement:
--   A rooted minimum cut is inclusion-minimal exactly when it is the smallest rooted minimum cut through each of its vertices.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative arc weights $w$, and let $S$ be a rooted minimum cut. The following are equivalent:
--
--   1. $S$ is *minimal*: no rooted minimum cut is properly contained in $S$;
--   2. for every $v\in S$, every rooted minimum cut $S'$ with $v\in S'$ satisfies $S\subseteq S'$.
--
--   In the notation of `rooted_min_cut_extremal`, the minimal rooted minimum cuts are exactly the sets $S$ with $S=S_{\min}(v)$ for every $v\in S$, where $S_{\min}(v)$ is the smallest rooted minimum cut containing $v$. This identifies the minimal cuts with the classes of the relation $S_{\min}(u)=S_{\min}(v)$ among their vertices. Together with `minimal_rooted_min_cuts_disjoint`, it describes the bottom layer of the lattice of rooted minimum cuts.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (rooted minimum cuts, p. 2) and Theorem 2.1 (cut recovery, [CLN+22]); uncrossing of rooted minimum cuts characterizes the inclusion-minimal ones; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem minimal_rooted_min_cut_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (S : Finset (Fin n)) (hS : IsRootedMinimum G w r S) :
    (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ↔
      ∀ v ∈ S, ∀ S', IsRootedMinimum G w r S' → v ∈ S' → S ⊆ S' := by sorry

end DirectedGlobalMincut.Sampling
