-- Prove2me | Theorems.hex_f8.hex_41.Thm_DirectedGlobalMincut_Sampling_demand_flow_not_fractional_arborescence
-- name    : DirectedGlobalMincut.Sampling.demand_flow_not_fractional_arborescence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:33:24.129057+00:00
-- url     : https://prove2.me/theorems/f841d273-5fbb-55a6-8f87-ef48b3deeec0
-- title:
--   Figure 2: a demand-satisfying flow in $H_T$ whose projection misses a rooted cut
-- statement:
--   Figure 2: a demand-satisfying flow whose projection is not a fractional arborescence.
--
--   Claim 4.1 shows that if a flow $g_0$ in the auxiliary network $H_T$ routes the demand $d$, then its projection $h=g_0|_E$ satisfies $(\mathbf 1_T+h)(\delta^-(S))\ge2$ for every rooted cut $S$. The stronger property
--   $$h(\delta^-(S))\ge1\quad\text{for every nonempty } S\subseteq V\setminus\{r\}$$
--   would strengthen Lemma 2.2 to $\mathbb E[\mathbf 1_{T'}\mid T]\le q$. This theorem shows the stronger property fails, even when the flow respects the capacities $q$ and $q$ dominates a point of the arborescence polytope $\mathcal A_r$.
--
--   There exist:
--
--   1. a digraph $G$ on vertices $\{r=0,1,2,3\}$ with $8$ arcs;
--   2. a spanning $r$-arborescence $T$ of $G$;
--   3. capacities $q$ that dominate a point of $\mathcal A_r$;
--   4. a feasible flow $g$ in $H_T$ with capacities $q$ routing the demand $d$;
--
--   such that its projection $h$ vanishes on all arcs entering some rooted cut $S$:
--   $$h(\delta^-(S))=0 .$$
--
--   Concretely, $T=\{r\to v_1,\ r\to v_2,\ v_1\to v_3\}$, $q\equiv\tfrac12$, and $S=\{v_1,v_2,v_3\}$. The other five arcs, together with $v_1\to v_3$, form both orientations of the three pairs in $S$, and $h=\tfrac12$ on each of these six arcs. This is the example of Figure 2 of the source.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.2, p. 6 (note after Claim 4.1: 'If we were able to show that h(delta^-(S)) >= 1 for any non-empty root-excluding set S, we could use it to significantly strengthen Lemma 2.2 ... Unfortunately, this is not true in general. See Figure 2.') and Figure 2, p. 7; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
namespace DirectedGlobalMincut.Sampling

theorem demand_flow_not_fractional_arborescence :
    ∃ (G : Graph 4 8) (T : Finset (Fin 8)) (q : Fin 8 → ℝ)
      (g : WarmNode (0 : Fin 4) T × WarmNode (0 : Fin 4) T → ℝ),
      AllArcs G ∧ IsTree G 0 T ∧ Dominates G 0 q ∧ FeasibleFlow (warmNetwork G 0 T q) g ∧
      ∃ S, IsRootedCut 0 S ∧ cutWeight G (warmProjection G 0 T g) S = 0 := by sorry

end DirectedGlobalMincut.Sampling
