-- Prove2me | Theorems.hex_f1.hex_1a.Thm_DirectedGlobalMincut_Sampling_lemma_2_2_sparse
-- name    : DirectedGlobalMincut.Sampling.lemma_2_2_sparse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:37:33.688331+00:00
-- url     : https://prove2.me/theorems/f11aa814-1b56-549d-9c97-86fd5c16001e
-- title:
--   Lemma 2.2 with an output law on at most $2(m+1)$ arborescences
-- statement:
--   Lemma 2.2 (marginal contraction) with an output law on at most $2(m+1)$ arborescences.
--
--   Let $G=(V,E)$ be a digraph with $m$ arcs and root $r$, let $T$ be a spanning $r$-arborescence, and let $q\in\mathbb R^E_{\ge0}$ dominate some point of the arborescence polytope $\mathcal A_r$. Then there are $k\le2(m+1)$ spanning $r$-arborescences $U_1,\dots,U_k$ and probabilities $c_1,\dots,c_k>0$ with $\sum_ic_i=1$ such that the random arborescence $T'$ equal to $U_i$ with probability $c_i$ satisfies
--   $$\mathbb E[\mathbf 1_{T'}\mid T]=\sum_ic_i\,\mathbf 1_{U_i}\le\frac{\mathbf 1_T+q}{2}.$$
--
--   This is the existence statement of Lemma 2.2, sharpened with a bound on the support of the sampling law. The law is that of Algorithm 1 driven by a point $x\le q$ of $\mathcal A_r$; such an $x$ lies in the Lemma 3.1 polytope $P_T$ (`arborescence_polytope_subset_cut_polytope`), and Algorithm 1 has a law on at most $2(m+1)$ outcomes (`algorithm_1_sparse`).
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2 (Marginal Contraction), p. 2: given an r-arborescence T and q dominating some point of A_r, sample T' with E[1_{T'} | T] <= (1_T + q)/2; here the sampling law is supported on at most 2(m+1) arborescences; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem lemma_2_2_sparse {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), k ≤ 2 * (m + 1) ∧
      (∀ i, 0 < c i) ∧ ∑ i, c i = 1 ∧ (∀ i, IsTree G r (U i)) ∧
      ∀ e, ∑ i, c i * incidence (U i) e ≤ (incidence T e + q e) / 2 := by sorry

end DirectedGlobalMincut.Sampling
