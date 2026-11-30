-- Prove2me | Theorems.hex_e8.hex_ff.Thm_DetPermanentApprox_Main_eq_2_7_degree_bound
-- name    : DetPermanentApprox.Main.eq_2_7_degree_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:32:54.778637+00:00
-- url     : https://prove2.me/theorems/e8ff6102-a535-4e10-bb53-42ea6a83b973
-- title:
--   Eq. (2.7): vertex weight bound $t/(1-t)^2$ at a dual minimizer
-- statement:
--   This is the vertex weight bound (2.7) at a minimizer of the dual objective.
--
--   Let $n\ge1$ and let $A\in\mathbb R_{\ge0}^{n\times n}$ have positive permanent and total support (every positive entry lies on a permutation of positive entries). Let $G=G_A$ be its bipartite support graph on the vertex set $V=L\sqcup R$, with edge weights $A_e$. For a vertex field $\theta\in\mathbb R^V$ write $w_A(\theta)_{uv}=A_{uv}e^{\theta_u+\theta_v}$, and for $0<t<1$ let
--   $$\Phi_{A,t}(\theta)=\log Z_G(w_A(\theta))-t\sum_{v\in V}\theta_v .$$
--   If $\theta$ is a minimizer of $\Phi_{A,t}$ over $\mathbb R^V$, then for every vertex $v\in V$
--   $$\sum_{e\ni v} w_A(\theta)_e\;\le\;\frac{t}{(1-t)^2}.$$
--
--   At a minimizer every vertex is matched with probability exactly $t$ under the Gibbs measure, and the Heilmann–Lieb correlation inequality (Claim 2.5) gives $\mathbb P(e\in M)\ge w_e(1-t)^2$ for every edge; summing over the edges at $v$ yields the bound. It bounds the total edge weight at each vertex by a constant depending only on $t$, which is the region on which the convex polynomial surrogate of Section 3 is valid; it is used in Lemma 2.4, Section 4.2 and Appendix A.
--
--   **Formalization Note** The sum ranges over all support edges, with an indicator of incidence to $v$; the weights are `fieldWeights` of the support graph.
-- source:
--   Dong–Jain, A deterministic (1+ε)^n approximation for the permanent of a nonnegative matrix, STOC 2027 submission #704, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/704.pdf, p.9–10, proof of Lemma 2.4, inequality (2.7)

import Mathlib
import Definitions.hex_08.hex_b2.Def_DetPermanentApprox_Main_Matchings

namespace DetPermanentApprox.Main

open Classical in
theorem eq_2_7_degree_bound {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (hs : TotalSupport A)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (θ : Vertex n → ℝ) (hθ : IsMinimizer (Phi A t) θ) (v : Vertex n) :
    (∑ e : Support A, if Incident (supportGraph A) v e then
      fieldWeights (supportGraph A) (supportWeights A) θ e else 0) ≤ t / (1 - t) ^ 2 := by sorry

end DetPermanentApprox.Main
