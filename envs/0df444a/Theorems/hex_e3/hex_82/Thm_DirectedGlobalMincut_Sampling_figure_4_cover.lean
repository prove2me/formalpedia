-- Prove2me | Theorems.hex_e3.hex_82.Thm_DirectedGlobalMincut_Sampling_figure_4_cover
-- name    : DirectedGlobalMincut.Sampling.figure_4_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:11:53.01332+00:00
-- url     : https://prove2.me/theorems/e3821355-4f4c-58bb-8d2b-b05758b365b6
-- title:
--   Figure 4: the segment-tree cover of $B[1,3]$ is $[1,2]$ and $\{t_3\}$
-- statement:
--   This is the segment-tree example of Figure 4.
--
--   Consider a heavy path whose four tree edges, in order, have sinks $t_1,t_2,t_3,t_4$, encoded as the list $[1,2,3,4]$. A segment-tree node is recorded as a triple $(\ell,u,d)$: the half-open position interval $[\ell,u)$ at depth $d$. Then:
--
--   1. the segment tree consists of the root $[1,4]$, its children $[1,2]$ and $[3,4]$, and the four leaves; in position form these are
--   $$(0,4,0),\ (0,2,1),\ (0,1,2),\ (1,2,2),\ (2,4,1),\ (2,3,2),\ (3,4,2);$$
--   2. the node $(0,2,1)$ covers the sinks $t_1,t_2$, and the node $(2,3,2)$ covers the single sink $t_3$;
--   3. the canonical cover of the interval $B[1,3]=\{t_1,t_2,t_3\}$, i.e. the set of maximal segment-tree nodes contained in it, is
--   $$\{[1,2],\ \{t_3\}\}=\{(0,2,1),\ (2,3,2)\}.$$
--
--   In the construction of $H'_T$, the node $y_e$ of an arc $e$ whose fundamental path meets the heavy path $B$ in $t_1,t_2,t_3$ is therefore joined to just these two segment-tree nodes, rather than to three sinks.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Figure 4 (p. 9) and Section 4.4 step 2 (p. 7): the segment tree over a heavy path with four sinks t1..t4 has nodes [1,4], [1,2], [3,4] and the leaves; the cover of B[1,3] consists of [1,2] and the singleton t3; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
open Classical

namespace DirectedGlobalMincut.Sampling

theorem figure_4_cover :
    segmentIntervals [1, 2, 3, 4] =
      [(0, 4, 0), (0, 2, 1), (0, 1, 2), (1, 2, 2), (2, 4, 1), (2, 3, 2), (3, 4, 2)] ∧
    intervalEdges [1, 2, 3, 4] (0, 2, 1) = [1, 2] ∧ intervalEdges [1, 2, 3, 4] (2, 3, 2) = [3] ∧
    intervalCover [1, 2, 3, 4] ({1, 2, 3} : Finset ℕ) = {(0, 2, 1), (2, 3, 2)} := by sorry

end DirectedGlobalMincut.Sampling
