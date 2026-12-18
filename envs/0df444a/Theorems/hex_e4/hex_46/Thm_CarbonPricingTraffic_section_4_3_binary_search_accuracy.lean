-- Prove2me | Theorems.hex_e4.hex_46.Thm_CarbonPricingTraffic_section_4_3_binary_search_accuracy
-- name    : CarbonPricingTraffic.section_4_3_binary_search_accuracy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:20:20.902361+00:00
-- url     : https://prove2.me/theorems/e446fc2b-c8fd-5cd4-9fd4-4f769b213f7e
-- title:
--   Accuracy of the price binary search for strongly monotone travel times
-- statement:
--   Let the travel times $\tau$ be continuous and **$\mu$-strongly monotone** on the set $F$ of feasible flows, for some $\mu>0$:
--   $$\mu\,\|x-y\|^2\;\le\;\langle\tau(x)-\tau(y),x-y\rangle\qquad\text{for all }x,y\in F.$$
--   Consider a single externality class with constant factors $g^1_{i,p}$, so $G(x)=\sum_{i,p}g^1_{i,p}x_{i,p}$, and write $K=\|g^1\|^2=\sum_{i,p}(g^1_{i,p})^2$. Then:
--
--   1. **Lipschitz externality.** For all prices $t_1,t_2$ and equilibria $x^1\in\mathrm{WE}(t_1)$, $x^2\in\mathrm{WE}(t_2)$,
--   $$\mu\,\bigl|G(x^2)-G(x^1)\bigr|\;\le\;K\,|t_2-t_1|.$$
--   2. **Accuracy of the minimal price.** Let $B\in\mathbb R$, and suppose some price $t_0\ge0$ has an equilibrium $x\in\mathrm{WE}(t_0)$ with $G(x)\le B$. Then there is a price $t^\star\in[0,t_0]$ with the following properties:
--      - every equilibrium at a price $t\ge t^\star$ respects $B$;
--      - no equilibrium at a price $t\in[0,t^\star)$ respects $B$;
--      - if $t^\star>0$, then for every price $t$ and every $x\in\mathrm{WE}(t)$,
--   $$\mu\,\bigl|G(x)-B\bigr|\;\le\;K\,|t-t^\star|.$$
--
--   After Remark 4.1, the paper computes the minimal price by a binary search, which only ever brackets $t^\star$ in an interval. This result quantifies what a bracket of width $\delta$ guarantees under strong monotonicity. Its upper end respects the budget, and every price in it misses the budget by at most $K\delta/\mu$. Hence $O(\log(t_0K/(\mu\varepsilon)))$ bisection steps suffice for accuracy $\varepsilon$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, paragraph after Remark 4.1, p. 25 (binary search for the minimal price) and Lemma 4.1, p. 25; quantitative version for strongly monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Accuracy of the price binary search for strongly monotone travel times** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, binary search for
the minimal price after Remark 4.1, p. 25, quantified via Lemma 4.1, p. 25). Let `τ` be continuous
and `μ`-strongly monotone on `F` (`μ > 0`), and let a single externality class have constant factors
`g1`; write `K = ∑ g1(i,p)²`.
(1) The equilibrium externality is Lipschitz in the price:
`μ |G(x₂) − G(x₁)| ≤ K |t₂ − t₁|` for all `x₁ ∈ WE(t₁)`, `x₂ ∈ WE(t₂)`.
(2) If some price `t₀ ≥ 0` has an equilibrium respecting `B`, there is a minimal implementing price
`t⋆ ∈ [0, t₀]` (every equilibrium at a price `≥ t⋆` respects `B`, none at a price in `[0, t⋆)`
does), and if `t⋆ > 0` then `μ |G(x) − B| ≤ K |t − t⋆|` for every price `t` and `x ∈ WE(t)`:
a price within `δ` of `t⋆` meets the budget up to `K δ / μ`. -/
theorem section_4_3_binary_search_accuracy (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g1 : N.Path → ℝ) :
    (∀ (t₁ t₂ : ℝ), ∀ x₁ ∈ N.WE1 τ g1 t₁, ∀ x₂ ∈ N.WE1 τ g1 t₂,
      μ * |N.G1 g1 x₂ - N.G1 g1 x₁| ≤ (∑ ip, g1 ip ^ 2) * |t₂ - t₁|) ∧
    ∀ (B t₀ : ℝ), 0 ≤ t₀ → (∃ x ∈ N.WE1 τ g1 t₀, N.G1 g1 x ≤ B) →
      ∃ ts : ℝ, 0 ≤ ts ∧ ts ≤ t₀ ∧
        (∀ t, ts ≤ t → ∀ x ∈ N.WE1 τ g1 t, N.G1 g1 x ≤ B) ∧
        (∀ t, 0 ≤ t → t < ts → ∀ x ∈ N.WE1 τ g1 t, B < N.G1 g1 x) ∧
        (0 < ts → ∀ t, ∀ x ∈ N.WE1 τ g1 t, μ * |N.G1 g1 x - B| ≤ (∑ ip, g1 ip ^ 2) * |t - ts|) := by sorry

end CarbonPricingTraffic
