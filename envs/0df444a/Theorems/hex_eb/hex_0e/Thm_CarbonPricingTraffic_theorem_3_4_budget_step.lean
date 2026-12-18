-- Prove2me | Theorems.hex_eb.hex_0e.Thm_CarbonPricingTraffic_theorem_3_4_budget_step
-- name    : CarbonPricingTraffic.theorem_3_4_budget_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:50.835296+00:00
-- url     : https://prove2.me/theorems/eb0ed8e9-cbcb-54df-be52-5056734a88e5
-- title:
--   Theorem 3.4 (proof): the fixed point respects $B'$ and satisfies the price bound (4)
-- statement:
--   Consider the fixed point $(x^*,\lambda^*)$ in the proof of Theorem 3.4, a flow $y$ strictly respecting the budget $B$, and $(\alpha_j,\beta_j)$-smooth externalities with $\alpha_j>0$ and $\beta_j<1$. Write $\delta_j=B_j-G_j(y)>0$, $B'_j=\frac{\alpha_j}{1-\beta_j}B_j$, and $D\ge\langle\tau(x^*),y-x^*\rangle$. Assume:
--
--   1. $\lambda^*_j\ge0$, $\lambda^*_j\,(G_j(x^*)-B'_j)\ge0$ (eq. (5)), and $\lambda^*_j=M_j$ whenever $G_j(x^*)>B'_j$, where $M_j>D/(\alpha_j\delta_j)$;
--   2. the optimality of the first component: $\sum_{j}\lambda^*_j\langle g_j(x^*),x^*-y\rangle\le\langle\tau(x^*),y-x^*\rangle\le D$;
--   3. smoothness: $\langle g_j(x^*),y\rangle\le\alpha_jG_j(y)+\beta_jG_j(x^*)$.
--
--   Then for every $j$
--   $$
--   \lambda^*_j\le\frac{D}{\alpha_j\,\delta_j}\qquad\text{and}\qquad G_j(x^*)\le B'_j=\frac{\alpha_j}{1-\beta_j}B_j .
--   $$
--
--   This is the concluding argument of Theorem 3.4. It proves both the price bound (4) and that the fixed-point equilibrium respects the relaxed budget $B'$.
--
--   **Formalization Note** The quantities $G_j(x^*)$, $G_j(y)$, $\langle g_j(x^*),y\rangle$ and $\langle\tau(x^*),y-x^*\rangle$ enter as real numbers satisfying the stated relations.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.4, p. 15, eqs. (4)-(5)

import Mathlib

namespace CarbonPricingTraffic

/-- **The budget step in the proof of Theorem 3.4** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 15). Write `Gx_j = G_j(x*)`,
`Gy_j = G_j(y)`, `Gxy_j = ⟨g_j(x*), y⟩`, `T = ⟨τ(x*), y - x*⟩`, `δ_j = B_j - G_j(y) > 0` and
`B'_j = α_j / (1 - β_j) · B_j`. Suppose the fixed point `(x*, λ*)` satisfies
* `λ*_j ≥ 0`, `λ*_j (G_j(x*) - B'_j) ≥ 0` (eq. (5)) and `λ*_j = M_j` whenever `G_j(x*) > B'_j`,
  where `M_j > D / (α_j δ_j)`;
* the first-component optimality `∑_j λ*_j ⟨g_j(x*), x* - y⟩ ≤ ⟨τ(x*), y - x*⟩ ≤ D`;
* `(α_j, β_j)`-smoothness `⟨g_j(x*), y⟩ ≤ α_j G_j(y) + β_j G_j(x*)` with `α_j > 0`, `β_j < 1`.
Then `λ*_j ≤ D / (α_j δ_j)` (the price bound (4)) and `G_j(x*) ≤ B'_j` for every `j`. -/
theorem theorem_3_4_budget_step {J : Type} [Fintype J] (Gx Gy Gxy α β B lam M : J → ℝ) (T D : ℝ)
    (hα : ∀ j, 0 < α j) (hβ : ∀ j, β j < 1) (hδ : ∀ j, Gy j < B j) (hlam : ∀ j, 0 ≤ lam j)
    (hM : ∀ j, D / (α j * (B j - Gy j)) < M j)
    (h5 : ∀ j, 0 ≤ lam j * (Gx j - α j / (1 - β j) * B j))
    (hsat : ∀ j, α j / (1 - β j) * B j < Gx j → lam j = M j)
    (hVI : ∑ j, lam j * (Gx j - Gxy j) ≤ T) (hT : T ≤ D)
    (hsm : ∀ j, Gxy j ≤ α j * Gy j + β j * Gx j) :
    (∀ j, lam j ≤ D / (α j * (B j - Gy j))) ∧ ∀ j, Gx j ≤ α j / (1 - β j) * B j := by sorry

end CarbonPricingTraffic
