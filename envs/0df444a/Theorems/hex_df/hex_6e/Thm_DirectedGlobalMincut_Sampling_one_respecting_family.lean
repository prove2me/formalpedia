-- Prove2me | Theorems.hex_df.hex_6e.Thm_DirectedGlobalMincut_Sampling_one_respecting_family
-- name    : DirectedGlobalMincut.Sampling.one_respecting_family
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:54.611271+00:00
-- url     : https://prove2.me/theorems/df6e2eca-e7ab-5488-9700-d456d907af6c
-- title:
--   $(2(m+1))^t$ arborescences 1-respect every rooted minimum cut ($2^t\ge16n$)
-- statement:
--   A small family of arborescences that 1-respects every rooted minimum cut.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices and $m$ arcs with root $r$ and nonnegative weights $w$. Let $\lambda\ge1$ be the minimum rooted cut weight, attained by some rooted cut. Let $T_0$ be a spanning $r$-arborescence, and let $t$ satisfy $2^t\ge16n$, for instance $t=\lceil\log_2(16n)\rceil$. Then there is a family $\mathcal F$ of spanning $r$-arborescences with
--   $$|\mathcal F|\le(2(m+1))^t$$
--   such that every rooted minimum cut $S^*$ (with $w(\delta^-(S^*))=\lambda$) is 1-respected by some $T\in\mathcal F$, i.e. $|T\cap\delta^-(S^*)|=1$.
--
--   The family is the support of the final tree $T_t$ of the sampling procedure of Theorem 1.1. That procedure uses the guess $L$ from the binary search of footnote 1 and a marginal contraction kernel with at most $2(m+1)$ outcomes per round. Since $T_t$ 1-respects every rooted minimum cut with probability greater than $1/2$, some tree in its support does. With $t=\lceil\log_2(16n)\rceil$, the family has size $m^{O(\log n)}$, quasi-polynomial in the input, and serves all rooted minimum cuts at once.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: t = ceil(log2(16n)) rounds of Lemma 2.2 give a tree 1-respecting S* with probability > 1/2) with footnote 1 (binary search for L) and Lemma 2.2 (p. 2): the support of the final tree is a family of at most (2(m+1))^t arborescences that 1-respects every rooted minimum cut; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respecting_family {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 1 ≤ lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∃ S, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, w e = lam)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ F : Finset (Finset (Fin m)), F.card ≤ (2 * (m + 1)) ^ t ∧ (∀ T ∈ F, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, w e = lam → ∃ T ∈ F, OneRespects G T S := by sorry

end DirectedGlobalMincut.Sampling
