-- Prove2me | Theorems.hex_e4.hex_80.Thm_InflMaxAdapt_arcDP_eq_edgeDP
-- name    : InflMaxAdapt.arcDP_eq_edgeDP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:51.030879+00:00
-- url     : https://prove2.me/theorems/e4805f35-da2f-5835-b464-02bc2f42c66a
-- title:
--   Arc and edge dynamic programs coincide for undirected instances
-- statement:
--   Let $V$ be finite and $p:V\times V\to[0,1]$ symmetric, and let $q$ be the induced edge probabilities $q(\{u,v\})=p(u,v)$. For every number $m$ of remaining probes and every set $W\subseteq V$ of already active vertices,
--   $$\mathrm{DP}^{\mathrm{arc}}_m(W)=\mathrm{DP}^{\mathrm{edge}}_m(W),$$
--   where $\mathrm{DP}^{\mathrm{arc}}$ and $\mathrm{DP}^{\mathrm{edge}}$ are the dynamic programs over active sets in the arc and edge models (definition `InflMaxAdapt_DP`): $\mathrm{DP}_0(W)=|W|$ and $\mathrm{DP}_{m+1}(W)=\max_v\mathbb E[\mathrm{DP}_m(W\cup\mathrm{New}(W,v))]$, with $\mathrm{New}(W,v)$ the vertices reached from $v\notin W$ by live arcs (edges) avoiding $W$.
--
--   The point is that the newly activated set $\mathrm{New}(W,v)$ has the same law in both models, being the cascade of $\{v\}$ in the instance restricted to $V\setminus W$. Together with the identification of the adaptive value with the dynamic program, this yields the adaptive half of footnote 3 of the source.
-- source:
--   de Azevedo–Hennebelle, Adaptivity Gaps for Influence Maximization: Percolation and Depletion (STOC 2027 submission), Section 2, footnote 3 (printed p.5)

import Mathlib
import Definitions.hex_5a.hex_b2.Def_InflMaxAdapt_DP
import Definitions.hex_a4.hex_b5.Def_InflMaxAdapt_symmToEdge

namespace InflMaxAdapt

/-- For an undirected instance the arc-model and edge-model dynamic programs coincide. -/
theorem arcDP_eq_edgeDP {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (h : IsUndirected p) (m : ℕ) (W : Finset V) :
    arcDP p m W = edgeDP (symmToEdge p h) m W := by sorry

end InflMaxAdapt
