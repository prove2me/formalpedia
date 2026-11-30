-- Prove2me | Theorems.hex_ff.hex_f3.Thm_MetricTSPSublinear_lemma_5_3_regions
-- name    : MetricTSPSublinear.lemma_5_3_regions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:23:28.268846+00:00
-- url     : https://prove2.me/theorems/fff3264e-374a-5a4f-bd59-4ea71fa4a91a
-- title:
--   Lemma 5.3: the feasible regions $I_v$ ($I_s=\{s\}$, pairwise ball conditions)
-- statement:
--   Three facts about the feasible regions in the proof of **Lemma 5.3** of Azarmehr–Behnezhad. For a dominated tree $C$ spanning the terminals $S$ and a vertex $v$, the paper defines
--   $$I_v=\{x\in\mathcal R(C):\ d_C(x,s)\le d(v,s)\ \text{for every } s\in S\}=\bigcap_{s\in S}B^v_s,\qquad B^v_s=\{x:\ d_C(x,s)\le d(v,s)\}.$$
--   It then argues:
--
--   1. "for a terminal $s$, the set $I_s$ consists of the single point $s$, and hence $q_s=s$";
--   2. "Take any two terminals $s,t\in S$. Since $C$ is dominated by the metric, we have that $d_C(s,t)\le d(s,t)\le d(v,s)+d(v,t)$. That is, the length of the $C$-path from $s$ to $t$ is at most the sum of the radii of $B^v_s$ and $B^v_t$";
--   3. "Take $x\in I_u$ and a terminal $s\in S$. Then, it holds that $d_C(x,s)\le d(u,s)\le h+d(v,s)$", where $h=d(u,v)$.
--
--   **Setting.** $X$ is a metric space (the continuous tree $\mathcal R(C)$), and each terminal $s\in S$ is a point $\iota(s)\in X$. The function $d$ is a metric on the vertices: $d(v,v)=0$, symmetric, and satisfying the triangle inequality. $C$ is dominated on terminals: $d_C(\iota(s),\iota(t))\le d(s,t)$ for $s,t\in S$.
--
--   **Claim.**
--
--   1. For every terminal $s\in S$, $I_s=\{\iota(s)\}$.
--   2. For every vertex $v$ and terminals $s,t$, $d_C(\iota(s),\iota(t))\le d(v,s)+d(v,t)$.
--   3. For all vertices $u,v$, every $x\in I_u$ and every terminal $s$ satisfy $d_C(x,\iota(s))\le d(u,v)+d(v,s)$.
--
--   Items 2 and 3 are the pairwise-intersection conditions to which the Helly property of subtrees (Lemma 3.1) is applied. Item 1 gives $q_s=s$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 5.3, proof of Lemma 5.3 (pp.17-18)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_5_3_regions {X V : Type} [MetricSpace X] (S : Set V) (ι : V → X) (d : V → V → ℝ)
    (hself : ∀ v, d v v = 0) (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (hdom : ∀ s ∈ S, ∀ t ∈ S, dist (ι s) (ι t) ≤ d s t) :
    (∀ s ∈ S, {x : X | ∀ t ∈ S, dist x (ι t) ≤ d s t} = {ι s}) ∧
    (∀ v, ∀ s ∈ S, ∀ t ∈ S, dist (ι s) (ι t) ≤ d v s + d v t) ∧
    (∀ u v, ∀ x ∈ {x : X | ∀ t ∈ S, dist x (ι t) ≤ d u t}, ∀ s ∈ S, dist x (ι s) ≤ d u v + d v s) := by sorry

end MetricTSPSublinear
