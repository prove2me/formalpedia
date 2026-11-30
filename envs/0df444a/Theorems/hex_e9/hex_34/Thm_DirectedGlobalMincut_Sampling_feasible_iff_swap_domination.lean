-- Prove2me | Theorems.hex_e9.hex_34.Thm_DirectedGlobalMincut_Sampling_feasible_iff_swap_domination
-- name    : DirectedGlobalMincut.Sampling.feasible_iff_swap_domination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:01:58.712475+00:00
-- url     : https://prove2.me/theorems/e934ba2a-d77a-5553-9a0d-d364c9968189
-- title:
--   $H_T$ is feasible iff $q$ dominates a convex combination of swap structures
-- statement:
--   This is an exact feasibility criterion for the max-flow call in Lemma 3.1.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $q\in\mathbb R_{\ge0}^E$ be the capacities of the arcs $s_{\mathrm{head}(e)}\to y_e$ of $H_T$. Then $H_T$ has a feasible flow (nonnegative, within capacities, satisfying the demands) if and only if
--   $$q\ \ge\ \sum_i w_i\,\mathbf 1_{R_i}$$
--   for some convex combination ($w_i\ge0$, $\sum_iw_i=1$) of swap structures $R_i$ of $T$. A swap structure is an arc set with in-degree exactly one at every $v\ne r$ and none at $r$ that admits a bijection $\sigma:T\to R$ with $f\in P_T(\sigma(f))$.
--
--   Claim 4.2 gives the sufficient condition that $q$ dominates a convex combination of $r$-arborescences. Every arborescence is a swap structure, but not conversely (`swap_structure_not_arborescence`), so the condition here is weaker and in fact exact. This explains `feasible_flow_without_domination`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.3, Claim 4.2 (Feasibility), p. 7: exact feasibility criterion for the max-flow call of Lemma 3.1 -- a feasible flow on H_T with capacities q exists iff q dominates a convex combination of swap structures (Claim 4.2 assumes q dominates a convex combination of arborescences); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem feasible_iff_swap_domination {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e) :
    (∃ g, FeasibleFlow (warmNetwork G r T q) g) ↔
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (R : ι → Finset (Fin m))
      (σ : ι → {f // f ∈ T} → Fin m),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < w i → R i ⊆ G.arcs ∧ (∀ a ∈ R i, G.head a ≠ r) ∧
        (∀ v, v ≠ r → ∃! a, a ∈ R i ∧ G.head a = v) ∧ Function.Injective (σ i) ∧
        (∀ e ∈ R i, ∃ f, σ i f = e) ∧ (∀ f, σ i f ∈ R i ∧ f.1 ∈ pathEdges G T (σ i f))) ∧
      ∀ e, ∑ i, w i * incidence (R i) e ≤ q e := by sorry

end DirectedGlobalMincut.Sampling
