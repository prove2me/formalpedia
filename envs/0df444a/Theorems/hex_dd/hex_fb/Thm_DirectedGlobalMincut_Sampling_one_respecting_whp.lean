-- Prove2me | Theorems.hex_dd.hex_fb.Thm_DirectedGlobalMincut_Sampling_one_respecting_whp
-- name    : DirectedGlobalMincut.Sampling.one_respecting_whp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:06:02.050993+00:00
-- url     : https://prove2.me/theorems/ddfbc3e8-0a87-5516-aaaf-a5c11110eb38
-- title:
--   $c\lceil\log_2 n\rceil$ sampled trees miss a near-minimum rooted cut w.p. $\le n^{-c}$
-- statement:
--   With high probability one of $O(\log n)$ sampled trees $1$-respects each near-minimum rooted cut.
--
--   Let $G$ be a directed graph on $n$ vertices with root $r$ and integer arc weights $w$, and suppose every rooted cut has weight at least $k\ge1$. Let $0<L\le k$ and $c\in\mathbb N$. Then there is a probability distribution $\mu$ on spanning $r$-arborescences with the following property. Draw $R=c\lceil\log_2n\rceil$ independent trees from $\mu$. Then for every rooted cut $S$ (nonempty, $r\notin S$) with
--   $$w(\delta^{\mathrm{in}}(S))<\tfrac43L,$$
--   the probability that none of the $R$ trees $1$-respects $S$ is at most
--   $$n^{-c}.$$
--
--   This is the "with high probability" step of the proof of Theorem 1.1: running the sampling procedure independently $O(\log n)$ times ensures that some tree $1$-respects a fixed rooted minimum cut $S^*$, from which Theorem 2.1 recovers it.
--
--   **Formalization Note** The $R$-fold product law is written as a sum over $R$-tuples of edge sets weighted by $\prod_i\mu(x_i)$; $\lceil\log_2n\rceil$ is `Nat.clog 2 n`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'Repeat the above independently O(log n) times ... With high probability, one tree 1-respects S*'; explicit form with c * ceil(log2 n) repetitions and failure probability n^{-c}; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respecting_whp {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ)
    (k : ℕ) (hk : 1 ≤ k) (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hLk : L ≤ k) (c : ℕ) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, (w e : ℝ) < 4 / 3 * L →
        ∑ x : Fin (c * Nat.clog 2 n) → Finset (Fin m), (∏ i, (μ (x i)).toReal) *
          (if ∀ i, ¬ OneRespects G (x i) S then 1 else 0) ≤ 1 / (n : ℝ) ^ c := by sorry

end DirectedGlobalMincut.Sampling
