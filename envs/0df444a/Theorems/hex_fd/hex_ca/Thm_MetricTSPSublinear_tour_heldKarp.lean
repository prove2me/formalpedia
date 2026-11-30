-- Prove2me | Theorems.hex_fd.hex_ca.Thm_MetricTSPSublinear_tour_heldKarp
-- name    : MetricTSPSublinear.tour_heldKarp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:11:21.440275+00:00
-- url     : https://prove2.me/theorems/fdca85e2-62f7-5a03-a34e-18fe591da0e9
-- title:
--   Sec 2.1.1: a tour's incidence vector is a subtour-LP point of equal cost ($\mathrm{HK}\le\mathrm{TSP}$)
-- statement:
--   The tour side of the subtour-elimination LP referred to in **Section 2.1.1 (The Cut LP)** of Azarmehr–Behnezhad: "under metric weights, the Cut LP is equivalent to the well-known subtour-elimination LP up to rescaling [10, 13], which has served as a key tool in TSP approximation." Its role as a relaxation of TSP rests on the fact below.
--
--   **Setting.**
--
--   1. $n\ge3$, and $d$ is a symmetric cost on $V=\{0,\dots,n-1\}$.
--   2. $\pi$ is a tour, i.e. a cyclic ordering $\pi(0),\pi(1),\dots,\pi(n-1)$ of all vertices, with cost $c(\pi)=\sum_{i}d(\pi(i),\pi(i+1))$ (indices mod $n$).
--   3. A Held–Karp point is a symmetric $x$ with zero diagonal, $0\le x_{uv}\le1$, all degrees $\sum_ux_{vu}=2$, and $\sum_{u\in A}\sum_{v\notin A}x_{uv}\ge2$ for every $\emptyset\ne A\subsetneq V$.
--
--   **Claim.** The incidence vector of the tour,
--   $$x_{uv}=\begin{cases}1&\{u,v\}=\{\pi(i),\pi(i+1)\}\text{ for some }i,\\0&\text{otherwise,}\end{cases}$$
--   is a Held–Karp point, and its Held–Karp objective $\frac12\sum_u\sum_vd(u,v)\,x_{uv}$ equals $c(\pi)$.
--
--   Hence $\mathrm{HK}\le\mathrm{TSP}$. Combined with `cutLP_le_half_subtour`, this gives the chain $2K\le\mathrm{HK}\le\mathrm{TSP}$ behind inequality (2).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 (The Cut LP), subtour-elimination LP remark (p.3); standard relaxation fact

import Definitions.hex_fa.hex_29.Def_MetricTSP_model

namespace MetricTSPSublinear

theorem tour_heldKarp {n : ℕ} (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ) (hsym : ∀ u v, d u v = d v u)
    (π : Equiv.Perm (Fin n)) :
    ∃ x : Fin n → Fin n → ℝ, MetricTSP.IsHeldKarp x ∧
      (1 / 2) * ∑ u, ∑ v, d u v * x u v = MetricTSP.tourCost d π := by sorry

end MetricTSPSublinear
