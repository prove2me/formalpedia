-- Prove2me | Theorems.hex_e2.hex_d2.Thm_DirectedGlobalMincut_Sampling_global_min_cut_recoverable_of_pos
-- name    : DirectedGlobalMincut.Sampling.global_min_cut_recoverable_of_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:30:51.372665+00:00
-- url     : https://prove2.me/theorems/e2d2caa5-1c87-5110-bc04-e62cc2895042
-- title:
--   Positive cut weights: a global min cut is 1-respected in $G$ or $G^{\mathrm{rev}}$
-- statement:
--   In every digraph with positive cut weights, some global minimum cut is 1-respected by an arborescence of $G$ or of its reverse.
--
--   Let $G=(V,E)$ be a digraph on $n\ge2$ vertices with nonnegative arc weights $w$, such that every cut $\emptyset\ne S\subsetneq V$ has $w(\delta^-(S))>0$. This holds, for example, when $G$ is strongly connected and all weights are positive. Let $r\in V$. Then there are a spanning $r$-arborescence $T$ of $G$, a spanning $r$-arborescence $T'$ of the reverse graph $G^{\mathrm{rev}}$, and a global minimum cut $S$ such that
--   $$r\notin S\ \text{and}\ |T\cap\delta^-_G(S)|=1,\qquad\text{or}\qquad r\in S\ \text{and}\ |T'\cap\delta^-_{G^{\mathrm{rev}}}(V\setminus S)|=1 .$$
--
--   This is the hypothesis-free form of `global_min_cut_recoverable`. The global minimum cut exists by `global_min_cut_extremal_exists`, and its value $\lambda$ is positive by assumption. Together with Theorem 2.1 applied to $T$ and $T'$, it is the correctness statement of the algorithm of Theorem 1.1.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3) for graphs with positive global minimum cut value: a global minimum cut is 1-respected by an arborescence of G or, through its complement, of the reverse graph; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_min_cut_recoverable_of_pos {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hn : 2 ≤ n) (hpos : ∀ S, IsCut S → 0 < ∑ e ∈ G.enteringArcs S, w e) :
    ∃ T T', IsTree G r T ∧ IsTree (reverseGraph G) r T' ∧
      ∃ S, IsMinimumCut G w S ∧
        ((r ∉ S ∧ OneRespects G T S) ∨
          (r ∈ S ∧ OneRespects (reverseGraph G) T' (Finset.univ \ S))) := by sorry

end DirectedGlobalMincut.Sampling
