-- Prove2me | Theorems.hex_fb.hex_64.Thm_CarbonPricingTraffic_section_4_3_strongly_monotone_minimal_price_inverse_lipschitz
-- name    : CarbonPricingTraffic.section_4_3_strongly_monotone_minimal_price_inverse_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:00:41.57565+00:00
-- url     : https://prove2.me/theorems/fb6419f6-008f-5e12-89a7-a2b198dd03e5
-- title:
--   Strongly monotone travel times: a budget cut $\Delta B$ raises the minimal price by at least $\mu\,\Delta B/\|g\|^2$
-- statement:
--   For strongly monotone travel times, the minimal carbon price that implements an emission budget reacts at least linearly to a tightening of the budget. The constant is explicit: the strong-monotonicity modulus divided by the squared norm of the emission factors.
--
--   Let $F$ be the set of feasible flows and let the travel times $\tau$ be continuous and $\mu$-strongly monotone on $F$ for some $\mu>0$:
--   $$\mu\,\|x-y\|_2^2\le\langle\tau(x)-\tau(y),\,x-y\rangle\qquad(x,y\in F).$$
--   Let $g$ be constant externality factors, $G(x)=\sum_pg_px_p$, and for a budget $B$ let
--   $$\lambda^*(B)=\min\{\lambda\ge0:\ G(x)\le B\ \text{for some } x\in\mathrm{WE}(\lambda)\}$$
--   be the minimal implementing price, when it exists. Let $B_1\le B_2$ be budgets whose minimal implementing prices exist, and suppose every unpriced equilibrium $x^0\in\mathrm{WE}(0)$ has $G(x^0)\ge B_2$. Then
--   $$\mu\,(B_2-B_1)\le\bigl(\lambda^*(B_1)-\lambda^*(B_2)\bigr)\,\|g\|_2^2 .$$
--
--   In particular $\lambda^*$ is nonincreasing on this range of budgets. When $g\ne0$, a budget cut of $\Delta B$ requires a price increase of at least $\mu\,\Delta B/\|g\|_2^2$. The travel times need not be affine, separable or have a potential.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Theorem 5.2 (p. 32, minimal price); proof of Lemma 5.6 (p. 34); Lemma 4.1 and Remark 4.1 (p. 25); Lemma 3.1 (p. 10).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strongly monotone travel times: tightening the budget raises the minimal implementing price at
least linearly** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2: the minimal price `λ` with `G(x(λ)) ≤ B`, Theorem 5.2, p. 32, and its
well-definedness in the proof of Lemma 5.6, p. 34; Lemma 4.1, p. 25, monotonicity of the total
externality; Remark 4.1, p. 25; existence of equilibria, Lemma 3.1, p. 10). Let the travel times `τ`
be continuous and `μ`-strongly monotone on the feasible set (`μ ‖x − y‖² ≤ ⟨τ(x) − τ(y), x − y⟩`,
`μ > 0`), and let `g` be constant externality factors with `G(x) = ∑_p g_p x_p`. For budgets
`B₁ ≤ B₂` such that every unpriced equilibrium `x⁰ ∈ WE(0)` has `G(x⁰) ≥ B₂`, and whose minimal
implementing prices `λ*(Bᵢ) = min {λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≤ Bᵢ}` exist,
`μ (B₂ − B₁) ≤ (λ*(B₁) − λ*(B₂)) ‖g‖₂²`. -/
theorem section_4_3_strongly_monotone_minimal_price_inverse_lipschitz (N : Inst) (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ)
    (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) :
    ∀ B₁ B₂ l₁ l₂ : ℝ, B₁ ≤ B₂ → (∀ x₀ ∈ N.WE1 τ g0 0, B₂ ≤ N.G1 g0 x₀) →
      IsLeast {l | 0 ≤ l ∧ ∃ x ∈ N.WE1 τ g0 l, N.G1 g0 x ≤ B₁} l₁ →
      IsLeast {l | 0 ≤ l ∧ ∃ x ∈ N.WE1 τ g0 l, N.G1 g0 x ≤ B₂} l₂ →
      μ * (B₂ - B₁) ≤ (l₁ - l₂) * ∑ ip, g0 ip ^ 2 := by sorry

end CarbonPricingTraffic
