-- Prove2me | Theorems.hex_e3.hex_16.Thm_FTInterfacesQLDPC_lemma_41
-- name    : FTInterfacesQLDPC.lemma_41
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:43.16832+00:00
-- url     : https://prove2.me/theorems/e3164e8a-d155-59ef-aab1-54e795682e9f
-- title:
--   Lemma 41 — corruption probability of an antichain via node weight
-- statement:
--   Consider the failure process on the perfect binary tree of depth $z-1$ with $q_v\le\bar\delta^{2^{z-y}}$ for every node $v$ at depth $y$ and $0<\bar\delta\le\frac12$. For every set $\bar T$ of nodes satisfying eq. (151),
--   $$\Pr(X_v\in\{1,2\}\ \forall v\in\bar T)\le4^{|\bar T|}\,\bar\delta^{\,2W(\bar T)}\qquad(170),$$
--   where $W(\bar T)$ is the node weight. In particular, if $\bar T$ consists of leaves,
--   $$\Pr(X_v\in\{1,2\}\ \forall v\in\bar T)\le(2\bar\delta)^{2|\bar T|}\qquad(171).$$
--
--   For leaves this is the inclusion bound $\Pr(T\subseteq F)\le(2\bar\delta)^{|T|}$ needed to show that the output noise of the interface is local stochastic.
--
--   Differences from the source:
--   - generalization: Pr(X_v = 1 | X_{v^{(−1)}} = 0) = τ_{r−y} ≤ δ̄^{2^{z−y}}, one value per depth → independent failure probabilities q_v per node with q_v ≤ δ̄^{2^{z−y}}; reason: the per-depth model is the case q_v = τ_{r−y}; the proof uses only the upper bound and independence
-- source:
--   arXiv:2602.16948v2, Lemma 41, p. 58

import Mathlib
import Definitions.hex_41.hex_a4.Def_FTInterfacesQLDPC_FailureTree

namespace FTInterfacesQLDPC

/-- Lemma 41 (arXiv:2602.16948v2, p. 58). On the perfect binary tree of depth `z - 1` with
independent node failures of probabilities `q v ≤ δ̄^{2^{z-y}}` (`0 < δ̄ ≤ 1/2`), every set `T` of
nodes satisfying eq. (151) has `Pr(X_v ∈ {1,2} ∀ v ∈ T) ≤ 4^{|T|} δ̄^{2 W(T)}` (eq. (170)), with
`W(T)` the node weight; if `T` consists of leaves, `Pr(X_v ∈ {1,2} ∀ v ∈ T) ≤ (2 δ̄)^{2|T|}`
(eq. (171)). -/
theorem lemma_41 (z : ℕ) (q : Node z → ℝ) (δbar : ℝ) (hq : TreeHyp q δbar)
    (T : Finset (Node z)) (hT : IsTreeAntichain T) :
    treePr q (AllCorrupted T) ≤ 4 ^ T.card * δbar ^ (2 * nodeWeight T) ∧
    ((∀ v ∈ T, v.IsLeaf) → treePr q (AllCorrupted T) ≤ (2 * δbar) ^ (2 * T.card)) := by sorry

end FTInterfacesQLDPC
