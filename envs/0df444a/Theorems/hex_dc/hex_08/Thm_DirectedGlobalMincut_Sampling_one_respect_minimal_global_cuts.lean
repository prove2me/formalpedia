-- Prove2me | Theorems.hex_dc.hex_08.Thm_DirectedGlobalMincut_Sampling_one_respect_minimal_global_cuts
-- name    : DirectedGlobalMincut.Sampling.one_respect_minimal_global_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:11.771443+00:00
-- url     : https://prove2.me/theorems/dc083ed5-9111-56dd-91c5-22ef4c664064
-- title:
--   $T_t$ 1-respects all minimal global min cuts avoiding $r$ except w.p. $(n-1)(n-2)2^{-t}$
-- statement:
--   Iterated marginal contraction 1-respects all minimal global minimum cuts avoiding the root, except with probability $(n-1)(n-2)2^{-t}$.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with nonnegative arc weights $w$ and a vertex $r$. Let $\kappa$ be a marginal contraction kernel for $q$: every spanning $r$-arborescence $T$ is mapped to a random spanning $r$-arborescence $T'$ with $\mathbb E[\mathbf 1_{T'}\mid T]\le(\mathbf 1_T+q)/2$. Suppose $q(\delta^-(S))\le1$ for every global minimum cut $S$; for example $q=w/\lambda$ with $\lambda$ the global minimum cut value. Let $T_t$ be the arborescence after $t$ rounds from $T_0$. Then
--   $$\Pr\bigl[\exists\,S\ \text{minimal global min cut},\ r\notin S,\ |T_t\cap\delta^-(S)|\ne1\bigr]\le(n-1)(n-2)\,2^{-t}.$$
--   A global minimum cut is *minimal* if it properly contains no other global minimum cut.
--
--   This is the global-cut version of `one_respect_all_minimal_cuts`, for the case of Theorem 1.1 in which the minimum cut avoids $r$. At most $n-1$ minimal global minimum cuts avoid $r$ (`minimal_global_min_cuts_structure`). Each of them is a rooted cut with $q(\delta^-(S))\le1$, so `one_respect_family_union_bound` applies. The case $r\in S$ is symmetric in the reverse graph.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: a global minimum cut avoiding r is a rooted cut; E[X] <= q(delta^-(S)) + 2^{-t}(n-1)) with a union bound over the at most n-1 inclusion-minimal global minimum cuts avoiding r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respect_minimal_global_cuts {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsMinimumCut G w S ∧ (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧
          r ∉ S ∧ ¬ OneRespects G T S then 1 else 0) ≤
      ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by sorry

end DirectedGlobalMincut.Sampling
