-- Prove2me | Theorems.hex_fa.hex_bf.Thm_AgnosticTNS_Aux_R620_width_does_not_bound_degree
-- name    : AgnosticTNS.Aux.R620.width_does_not_bound_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:37:09.42355+00:00
-- url     : https://prove2.me/theorems/fabfbd07-3cc4-5de4-880a-a8a1cbf705a0
-- title:
--   Tree-cut width does not bound the decomposition tree's degree (Remark 6.20)
-- statement:
--   This makes precise the first claim of Remark 6.20 of Caro–McHugh–Strelchuk (degree of the tree-cut decomposition): tree-cutwidth controls the bag sizes and adhesions of a decomposition but does not by itself bound the maximum degree $\Delta(\hat T)$ of the decomposition tree.
--
--   For every $N\in\mathbb N$ there are a graph $G$ on $[n]$ and a tree-cut decomposition $(\mathcal T,\mathcal X)$ of $G$ such that
--
--   1. every bag $X_t$ is nonempty (so removing empty bags as in Lemma 6.13 does not change the decomposition, $\hat T=\mathcal T$);
--   2. the width satisfies $\max_t\max\{\operatorname{adh}(t),\operatorname{tor}(t)\}\le1$;
--   3. the decomposition tree has maximum degree $\Delta(\mathcal T)\ge N$.
--
--   One example is the edgeless graph on $N+1$ vertices with a star decomposition tree whose bags are the singletons: every adhesion is $0$, and in every torso all peripheral vertices are isolated and are suppressed, leaving the single core vertex. Hence $\Delta(\hat T)$ in (6.50) must be treated as a property of the chosen decomposition rather than of $G$.
--
--   **Formalization Note** Tree-cut decompositions, adhesion, torso size and width are the platform definitions `AgnosticTNS.Supplement.TreeCutDecomp`, `adh`, `tor` and `tcWidth`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 6.20 (Degree of the tree-cut decomposition), p.61; Definitions 6.3-6.6, pp.48-49

import Mathlib
import Definitions.hex_8f.hex_ab.Def_AgnosticTNS_Supplement_tcWidth
open Classical
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.R620

theorem width_does_not_bound_degree (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n),
      (∀ t, (D.X t).Nonempty) ∧ tcWidth G D ≤ 1 ∧ N ≤ D.T.maxDegree := by sorry

end AgnosticTNS.Aux.R620
