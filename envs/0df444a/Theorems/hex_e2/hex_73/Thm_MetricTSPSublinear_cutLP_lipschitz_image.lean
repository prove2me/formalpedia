-- Prove2me | Theorems.hex_e2.hex_73.Thm_MetricTSPSublinear_cutLP_lipschitz_image
-- name    : MetricTSPSublinear.cutLP_lipschitz_image
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:47:31.035147+00:00
-- url     : https://prove2.me/theorems/e2731313-cbe0-5c7b-b56f-759633143e5f
-- title:
--   1-Lipschitz images: $K(\varphi(S))\le K(S)$
-- statement:
--   Monotonicity of the induced Cut LP value $K(S)$ of Azarmehr–Behnezhad (Section 2.1.1, LP (P); Section 4.2: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$") under distance non-increasing maps.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ and $S\subseteq V$. Let $\varphi:V\to V$ be $1$-Lipschitz on $S$:
--   $$d(\varphi(u),\varphi(v))\le d(u,v)\qquad\text{for all }u,v\in S.$$
--
--   **Claim.**
--   $$K(\varphi(S))\;\le\;K(S).$$
--
--   So merging or contracting terminals by a map that does not increase distances never increases the Cut LP value. With $\varphi$ the identity this is an equality. In particular, identifying points (a $\varphi$ with collisions) can only decrease $K$, as long as no distance grows.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P) (p.2); Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_lipschitz_image {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (φ : Fin n → Fin n) (hφ : ∀ u ∈ S, ∀ v ∈ S, d (φ u) (φ v) ≤ d u v) :
    cutLP d (S.image φ) ≤ cutLP d S := by sorry

end MetricTSPSublinear
