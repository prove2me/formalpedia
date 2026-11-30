-- Prove2me | Theorems.hex_e0.hex_60.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point_real
-- name    : DirectedGlobalMincut.Sampling.edmonds_dominated_point_real
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:54:19.940649+00:00
-- url     : https://prove2.me/theorems/e060e4c2-99a9-5ff0-bdb2-4fa280303aab
-- title:
--   Real-weight Edmonds: rooted cuts $\ge\lambda$ give $x\in\mathcal A_r$ with $x\le w/\lambda$
-- statement:
--   Edmonds' dominated point for real weights.
--
--   Let $G$ be a directed graph with root $r$, let $w\ge0$ be **real** arc weights, and let $\lambda>0$ be such that every rooted cut (nonempty $S$ with $r\notin S$) has weight at least $\lambda$:
--   $$w(\delta^{\mathrm{in}}(S))\ge\lambda .$$
--   Then there is a point $x$ of the arborescence polytope $\mathcal A_r=\operatorname{conv}\{\mathbf 1_T:\ T\text{ a spanning } r\text{-arborescence}\}$ dominated by $w/\lambda$:
--   $$x_e\le\frac{w_e}{\lambda}\quad\text{for every arc } e .$$
--
--   In the proof of Theorem 1.1 this step is obtained from Edmonds' packing theorem, by viewing integer weights as multiplicities and averaging $\lambda$ disjoint arborescences. This statement removes the integrality assumption on $w$ and $\lambda$, so $q=w/L$ dominates a point of $\mathcal A_r$ for arbitrary nonnegative real weights.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'By Edmonds' packing theorem [Edm73], viewing weights as edge multiplicities gives lambda edge-disjoint arborescences. Their average x in A_r satisfies x_e <= w_e/lambda <= q(e)'; generalized from integer to arbitrary nonnegative real weights; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem edmonds_dominated_point_real {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e) :
    ∃ x ∈ arborescencePolytope G r, ∀ e, x e ≤ w e / lam := by sorry

end DirectedGlobalMincut.Sampling
