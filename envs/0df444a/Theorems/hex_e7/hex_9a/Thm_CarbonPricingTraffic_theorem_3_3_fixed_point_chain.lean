-- Prove2me | Theorems.hex_e7.hex_9a.Thm_CarbonPricingTraffic_theorem_3_3_fixed_point_chain
-- name    : CarbonPricingTraffic.theorem_3_3_fixed_point_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:52:59.866129+00:00
-- url     : https://prove2.me/theorems/e79a596c-df2b-5fcf-bc34-1a0680f04782
-- title:
--   Theorem 3.3 (proof): the inequality chain at the Kakutani fixed point
-- statement:
--   Let $P$ be a finite set of paths and $J$ a finite set of externality classes, and write $\langle u,v\rangle=\sum_{p\in P}u_pv_p$. Let $F\subseteq\mathbb R^P$ be the set of feasible flows, $x^*$ a flow, $y\in F$, and $\lambda^*_j\ge0$ prices. Write $\tau(x^*)$ for the travel time vector at $x^*$, $g_j(x^*)$ and $g_j(y)$ for the externality vectors, and $G_j(x)=\langle g_j(x),x\rangle$. Assume:
--
--   1. (first component of the Kakutani fixed point) $x^*$ minimizes $z\mapsto\langle\tau(x^*)+\sum_j\lambda^*_jg_j(x^*),z\rangle$ over $F$;
--   2. (smoothness (3) at $(x^*,y)$) $\langle g_j(x^*),y\rangle\le\alpha_jG_j(y)+\beta_jG_j(x^*)$ for every $j$;
--   3. $D\ge\langle\tau(x^*),y-x^*\rangle$, as for $D=\max_{x\in F}\langle\tau(x),y-x\rangle$ in (4).
--
--   Then
--   $$
--   \langle\tau(x^*),y-x^*\rangle\ \ge\ \sum_{j\in J}\lambda^*_j\,\langle g_j(x^*),x^*-y\rangle ,
--   $$
--   for every $j$
--   $$
--   \langle g_j(x^*),x^*-y\rangle=G_j(x^*)-\langle g_j(x^*),y\rangle\ \ge\ (1-\beta_j)\,G_j(x^*)-\alpha_j\,G_j(y),
--   $$
--   and therefore
--   $$
--   D\ \ge\ \langle\tau(x^*),y-x^*\rangle\ \ge\ \sum_{j\in J}\lambda^*_j\bigl((1-\beta_j)G_j(x^*)-\alpha_jG_j(y)\bigr).
--   $$
--
--   In the proof of Theorem 3.3 (implementability of the scaled budget $B'_j=\frac{\alpha_j}{1-\beta_j}B_j$), this chain turns the fixed point produced by Kakutani's theorem into the inequality from which the price bound (4) is derived; see `theorem_3_3_price_bound`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.3, p. 15 (the displays after eq. (5))

import Mathlib

namespace CarbonPricingTraffic

/-- **Inequality chain in the proof of Theorem 3.3** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 15). Let `x*` minimize
`z ↦ ⟨τ(x*) + ∑_j λ*_j g_j(x*), z⟩` over `F` (first component of the Kakutani fixed point), let
`y ∈ F`, and let each `g_j` satisfy the smoothness inequality (3) at `(x*, y)`. With
`G_j(x) = ⟨g_j(x), x⟩` and `D ≥ ⟨τ(x*), y - x*⟩`:
1. `⟨τ(x*), y - x*⟩ ≥ ∑_j λ*_j ⟨g_j(x*), x* - y⟩`;
2. `⟨g_j(x*), x* - y⟩ = G_j(x*) - ⟨g_j(x*), y⟩ ≥ (1 - β_j) G_j(x*) - α_j G_j(y)`;
3. `D ≥ ⟨τ(x*), y - x*⟩ ≥ ∑_j λ*_j ((1 - β_j) G_j(x*) - α_j G_j(y))`. -/
theorem theorem_3_3_fixed_point_chain {P J : Type} [Fintype P] [Fintype J] (F : Set (P → ℝ))
    (τx : P → ℝ) (gx gy : J → P → ℝ) (x y : P → ℝ) (lam α β : J → ℝ) (D : ℝ)
    (hy : y ∈ F) (hlam : ∀ j, 0 ≤ lam j)
    (hmin : ∀ z ∈ F, ∑ p, (τx p + ∑ j, lam j * gx j p) * x p ≤
      ∑ p, (τx p + ∑ j, lam j * gx j p) * z p)
    (hsmooth : ∀ j, ∑ p, gx j p * y p ≤ α j * ∑ p, gy j p * y p + β j * ∑ p, gx j p * x p)
    (hD : ∑ p, τx p * (y p - x p) ≤ D) :
    ∑ p, τx p * (y p - x p) ≥ ∑ j, lam j * ∑ p, gx j p * (x p - y p) ∧
    (∀ j, ∑ p, gx j p * (x p - y p) = ∑ p, gx j p * x p - ∑ p, gx j p * y p ∧
      ∑ p, gx j p * (x p - y p) ≥ (1 - β j) * ∑ p, gx j p * x p - α j * ∑ p, gy j p * y p) ∧
    D ≥ ∑ p, τx p * (y p - x p) ∧
    ∑ p, τx p * (y p - x p) ≥
      ∑ j, lam j * ((1 - β j) * ∑ p, gx j p * x p - α j * ∑ p, gy j p * y p) := by sorry

end CarbonPricingTraffic
