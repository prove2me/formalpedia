-- Prove2me | Theorems.hex_fa.hex_64.Thm_MetricTSPSublinear_tsp_le_closed_walk
-- name    : MetricTSPSublinear.tsp_le_closed_walk
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:16:44.520807+00:00
-- url     : https://prove2.me/theorems/fa6480be-08e3-59da-b599-7b276c307cb3
-- title:
--   Shortcutting: $\mathrm{TSP}\le$ cost of any spanning closed walk
-- statement:
--   Shortcutting closed walks: in a metric, every closed walk that visits all points costs at least the optimal tour. This is the shortcutting step in the proof of the upper bound $\mathrm{TSP}\le M+K$ of **Claim 3.3** of Azarmehr–Behnezhad, where an Euler tour of a spanning tree plus a $T$-join is turned into a Hamiltonian cycle, and in every tour construction of the paper that first builds a closed walk.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$, $n\ge1$. A closed walk of length $k$ is a sequence $f(0),f(1),\dots,f(k-1)\in V$, read cyclically. It is spanning if every point of $V$ occurs in it.
--
--   **Claim.** For every spanning closed walk $f$,
--   $$\mathrm{TSP}(d)\;\le\;\sum_{i=0}^{k-1}d\bigl(f(i),f(i+1\bmod k)\bigr).$$
--
--   Unlike `closed_walk_lower_bound`, which bounds the walk cost from below by $\max(M,2K)$, this compares the walk directly with the optimal tour.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3, p.11; shortcutting an Euler tour)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

namespace MetricTSPSublinear

theorem tsp_le_closed_walk {n k : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (f : Fin k → Fin n) (hf : Function.Surjective f) :
    MetricTSP.tspOpt d ≤ ∑ i, d (f i) (f (finRotate k i)) := by
  sorry

end MetricTSPSublinear
