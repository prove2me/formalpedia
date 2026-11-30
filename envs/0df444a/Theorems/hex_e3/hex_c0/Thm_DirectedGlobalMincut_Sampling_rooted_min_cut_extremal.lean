-- Prove2me | Theorems.hex_e3.hex_c0.Thm_DirectedGlobalMincut_Sampling_rooted_min_cut_extremal
-- name    : DirectedGlobalMincut.Sampling.rooted_min_cut_extremal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:19:05.128139+00:00
-- url     : https://prove2.me/theorems/e3c0eed1-fd5b-50ae-986e-1e1c75d70424
-- title:
--   Unique smallest and largest rooted minimum cuts containing $v$
-- statement:
--   Smallest and largest rooted minimum cuts through a vertex.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and nonnegative weights $w$, and let $v\in V$ lie in some rooted minimum cut. Then there are rooted minimum cuts $S_0\subseteq S_1$, both containing $v$, such that every rooted minimum cut $S$ with $v\in S$ satisfies
--   $$S_0\subseteq S\subseteq S_1 .$$
--
--   $S_0$ is the intersection and $S_1$ the union of all rooted minimum cuts containing $v$. Both are again rooted minimum cuts because rooted minimum cuts with a common vertex are closed under intersection and union (`rooted_min_cuts_lattice`). This gives canonical representatives of the minimum cuts through $v$, as used in cut-recovery arguments.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (rooted minimum cuts, p. 2) and Theorem 2.1 (cut recovery, [CLN+22]): for every vertex v contained in some rooted minimum cut there are a unique smallest and a unique largest rooted minimum cut containing v; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem rooted_min_cut_extremal {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (v : Fin n) (hex : ∃ S, IsRootedMinimum G w r S ∧ v ∈ S) :
    ∃ S₀ S₁, IsRootedMinimum G w r S₀ ∧ v ∈ S₀ ∧ IsRootedMinimum G w r S₁ ∧ v ∈ S₁ ∧
      ∀ S, IsRootedMinimum G w r S → v ∈ S → S₀ ⊆ S ∧ S ⊆ S₁ := by sorry

end DirectedGlobalMincut.Sampling
