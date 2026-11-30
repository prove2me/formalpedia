-- Prove2me | Theorems.hex_fd.hex_11.Thm_DirectedGlobalMincut_Sampling_lemma_3_1_all_trees_iff
-- name    : DirectedGlobalMincut.Sampling.lemma_3_1_all_trees_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:32:43.015135+00:00
-- url     : https://prove2.me/theorems/fd117ea1-1b25-5d54-8ed9-c09444b6d22b
-- title:
--   Lemma 3.1 converse: a support mixing flow at every arborescence iff $q$ dominates $\mathcal A_r$
-- statement:
--   The hypothesis of Lemma 3.1 (support mixing flow) is exactly what is needed for its conclusion to hold at every arborescence.
--
--   Let $G=(V,E)$ be a digraph with root $r$ that has at least one spanning $r$-arborescence, and let $q\in\mathbb R_{\ge0}^E$. The following are equivalent:
--
--   1. $q$ dominates some point of the arborescence polytope $\mathcal A_r$;
--   2. for every spanning $r$-arborescence $T$ there is a random integral flow $f:E\to\mathbb Z_{\ge0}$ (a finite probability distribution over integral vectors) such that
--       - (a) $\mathbb E[f]\le q$;
--       - (b) $f(E)=n-1$ always;
--       - (c) $(\mathbf 1_T+f)(\delta^-(S))\ge2$ always, for every nonempty $S\subseteq V$ with $r\notin S$.
--
--   The direction (1) $\Rightarrow$ (2) is the existence part of Lemma 3.1. The converse shows that the lemma is sharp: if the support mixing flow of Lemma 3.1 exists at every arborescence, then $q$ dominates a point of $\mathcal A_r$. For a single arborescence this converse fails (`feasible_flow_without_domination`).
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 3.1 (Support Mixing Flow), pp. 3 and 4: the randomized integral flow with (a) E[f] <= q, (b) f(E) = n-1, (c) (1_T + f)(delta^-(S)) >= 2 exists for every r-arborescence T if and only if q dominates some point of A_r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem lemma_3_1_all_trees_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : ∀ e, 0 ≤ q e) (hT : ∃ T, IsTree G r T) :
    Dominates G r q ↔ ∀ T, IsTree G r T →
      ∃ (k : ℕ) (c : Fin k → ℝ) (f : Fin k → Fin m → ℕ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
        (∀ i, ∑ e, f i e = n - 1 ∧
          ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + (f i e : ℝ)) S) ∧
        ∀ e, ∑ i, c i * (f i e : ℝ) ≤ q e := by sorry

end DirectedGlobalMincut.Sampling
