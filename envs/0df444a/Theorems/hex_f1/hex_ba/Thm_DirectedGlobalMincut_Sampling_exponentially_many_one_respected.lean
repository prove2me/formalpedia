-- Prove2me | Theorems.hex_f1.hex_ba.Thm_DirectedGlobalMincut_Sampling_exponentially_many_one_respected
-- name    : DirectedGlobalMincut.Sampling.exponentially_many_one_respected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:44:11.920133+00:00
-- url     : https://prove2.me/theorems/f1baac50-7c90-4349-ade8-a2cf04ad4f68
-- title:
--   One spanning arborescence can $1$-respect $2^{n-2}$ rooted cuts
-- statement:
--   A single arborescence can $1$-respect exponentially many rooted cuts.
--
--   For every $k\ge0$ there is a directed graph $G$ on $n=k+2$ vertices with root $0$, together with a spanning $0$-arborescence $T$ of $G$, such that at least $2^k=2^{n-2}$ rooted cuts $S$ (nonempty, $0\notin S$) are $1$-respected by $T$:
--   $$\#\{S:\ S\ne\emptyset,\ 0\notin S,\ |T\cap\delta^{\mathrm{in}}(S)|=1\}\ \ge\ 2^{k}.$$
--
--   The example: $T$ consists of an arc $0\to1$ and arcs $1\to j$ for $j=2,\dots,k+1$. Every set $S=\{1\}\cup A$ with $A\subseteq\{2,\dots,k+1\}$ is entered by the single tree arc $0\to1$.
--
--   In directed graphs, being $1$-respected does not determine a cut from its entering tree arc: the cut need not be a whole subtree, as it is in the undirected setting. So the cut recovery step (Theorem 2.1, [CLN+22]) cannot enumerate the cuts $1$-respected by a sampled tree and must find the best one with flow computations.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Theorem 2.1 (Cut recovery, [CLN+22, Theorem 2.7]), p. 2: recovering the minimum rooted cut 1-respected by a tree T; this example shows a single tree can 1-respect exponentially many rooted cuts, so recovery must use flow computations rather than enumeration; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem exponentially_many_one_respected (k : ℕ) :
    ∃ (G : DirectedGlobalMincut.Sampling.Graph (k + 2) (k + 1)) (T : Finset (Fin (k + 1))), IsTree G 0 T ∧
      2 ^ k ≤ (Finset.univ.filter (fun S : Finset (Fin (k + 2)) =>
        IsRootedCut 0 S ∧ OneRespects G T S)).card := by sorry

end DirectedGlobalMincut.Sampling
