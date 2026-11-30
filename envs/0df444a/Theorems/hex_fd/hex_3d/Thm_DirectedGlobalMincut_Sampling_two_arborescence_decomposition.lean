-- Prove2me | Theorems.hex_fd.hex_3d.Thm_DirectedGlobalMincut_Sampling_two_arborescence_decomposition
-- name    : DirectedGlobalMincut.Sampling.two_arborescence_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:51:41.012438+00:00
-- url     : https://prove2.me/theorems/fd3d48cc-759f-406c-8061-bfefa3a9f428
-- title:
--   $\mathbf 1_T+f$ splits into two arborescences (proof of Lemma 2.2)
-- statement:
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$, and let $T$ be a spanning out-arborescence of $G$ rooted at $r$. Let $f:E\to\mathbb Z_{\ge0}$ be an integral vector such that:
--
--   1. $f(E)=\sum_{e}f_e=n-1$;
--   2. every rooted cut $S$ (nonempty, $r\notin S$) satisfies $(\mathbf 1_T+f)(\delta^-(S))\ge2$.
--
--   Then the multigraph $G'$ with arc multiplicities $\mathbf 1_T+f$ is exactly the union of two spanning $r$-arborescences $T_1,T_2$:
--
--   $$\mathbf 1_{T_1}+\mathbf 1_{T_2}=\mathbf 1_T+f .$$
--
--   These are conditions (b) and (c) of the support-mixing flow (Lemma 3.1). The lemma justifies step 2 of the tree-sampling algorithm (Algorithm 1). Choosing $T'\in\{T_1,T_2\}$ uniformly at random gives $\mathbb E[\mathbf 1_{T'}]=\tfrac12(\mathbf 1_T+\mathbb E[f])$, which is the marginal-contraction bound of Lemma 2.2.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Lemma 2.2 from Lemma 3.1, p. 3 ("G' contains two edge-disjoint r-arborescences. Since Lemma 3.1(b) implies that G' is a graph on exactly 2n−2 multi-edges, G' is in fact a union of two edge disjoint r-arborescences"); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

namespace DirectedGlobalMincut.Sampling

theorem two_arborescence_decomposition {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (f : Fin m → ℕ) (hfE : ∑ e, f e = n - 1)
    (hcut : ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f e)) :
    ∃ T₁ T₂, IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        (if e ∈ T then 1 else 0) + f e := by sorry

end DirectedGlobalMincut.Sampling
