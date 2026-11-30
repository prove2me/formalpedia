-- Prove2me | Theorems.hex_e1.hex_e9.Thm_MetricTSPSublinear_tsp_contraction_le
-- name    : MetricTSPSublinear.tsp_contraction_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:45:59.316462+00:00
-- url     : https://prove2.me/theorems/e1e9a82c-25f3-5ecc-8159-e9d4fc58d3b5
-- title:
--   Contractions do not increase TSP
-- statement:
--   Contracting a metric space never increases the optimal tour. Azarmehr–Behnezhad replace points by representatives: points are contracted to a net and clusters to single vertices (Sections 5 and 8), and they need the tour of the contracted instance to be no longer than the original. This is the TSP counterpart of the Cut LP statement `cutLP_lipschitz_image`.
--
--   **Setting.** Let $d$ be a nonnegative cost function on $V=\{0,\dots,n-1\}$, and let $d'$ be a metric on $W=\{0,\dots,m-1\}$ with $m\ge1$. Let $\varphi:V\to W$ be surjective and $1$-Lipschitz:
--   $$d'(\varphi(u),\varphi(v))\le d(u,v)\qquad\text{for all }u,v\in V .$$
--
--   **Claim.**
--   $$\mathrm{TSP}(W,d')\;\le\;\mathrm{TSP}(V,d).$$
--
--   **Formalization Note.** Only $d'$ is assumed to be a metric. On $d$ the statement needs nothing beyond the Lipschitz inequality, which already forces $d\ge0$, since $d(u,u)\ge d'(\varphi(u),\varphi(u))=0$ and more generally $d(u,v)\ge d'(\varphi(u),\varphi(v))\ge0$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, contraction to nets/representatives (Sections 5, 8); cf. Claim 3.3

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

namespace MetricTSPSublinear

theorem tsp_contraction_le {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (d' : Fin m → Fin m → ℝ)
    (hd' : DoublingMST.IsMetric d') (φ : Fin n → Fin m) (hφ : Function.Surjective φ)
    (hlip : ∀ u v, d' (φ u) (φ v) ≤ d u v) :
    MetricTSP.tspOpt d' ≤ MetricTSP.tspOpt d := by
  sorry

end MetricTSPSublinear
