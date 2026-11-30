-- Prove2me | Theorems.hex_f9.hex_09.Thm_DirectedGlobalMincut_Sampling_tree_one_respects_singletons
-- name    : DirectedGlobalMincut.Sampling.tree_one_respects_singletons
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:04:53.050229+00:00
-- url     : https://prove2.me/theorems/f9097453-f49f-5465-a7ab-bb608b506780
-- title:
--   Every arborescence 1-respects every singleton $\{v\}$, $v\ne r$
-- statement:
--   Every spanning arborescence 1-respects every singleton rooted cut.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $v\ne r$. Then:
--
--   1. $|T\cap\delta^-(\{v\})|=1$;
--   2. $T$ contains no loop at $v$.
--
--   So whenever a rooted minimum cut is a singleton, as in the out-star of `minimal_rooted_min_cuts_sharp`, every arborescence 1-respects it and no sampling is needed. The randomness in Theorem 1.1 is needed only for rooted minimum cuts with at least two vertices. This is the case $S=\{v\}$ of `one_respects_iff_inside_count`: a single vertex can contain at most $|S|-1=0$ tree arcs, so exactly one tree arc enters it.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (1-respecting arborescences, p. 2): every spanning arborescence 1-respects every singleton rooted cut and has no loops; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem tree_one_respects_singletons {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (v : Fin n) (hv : v ≠ r) :
    OneRespects G T {v} ∧ ∀ e ∈ T, ¬ (G.tail e = v ∧ G.head e = v) := by sorry

end DirectedGlobalMincut.Sampling
