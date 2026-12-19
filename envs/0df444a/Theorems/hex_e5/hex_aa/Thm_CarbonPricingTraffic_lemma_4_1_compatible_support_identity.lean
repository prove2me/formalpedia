-- Prove2me | Theorems.hex_e5.hex_aa.Thm_CarbonPricingTraffic_lemma_4_1_compatible_support_identity
-- name    : CarbonPricingTraffic.lemma_4_1_compatible_support_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:15:22.506976+00:00
-- url     : https://prove2.me/theorems/e5aad462-0954-5970-affe-bebc269f564f
-- title:
--   Emission–price identity for equilibria with compatible (e.g. equal) supports
-- statement:
--   Lemma 4.1 (p. 25) bounds how the total externality responds to the price. Section 5 (pp. 28–30) shows that, while the equilibrium stays on a fixed edge state, it moves affinely in the price. This theorem gives an exact identity for the emission response between two equilibria that are *mutually compatible*: each uses only paths that are cheapest for the other. Equilibria with the same support are the main example. No potential and no monotonicity are needed.
--
--   **Setting.** Let $\tau$ be an arbitrary travel-time function and $g_{i,p}$ a constant single externality, with total externality $G(x)=\sum_{(i,p)}g_{i,p}x_{i,p}$. Let $x^1\in\mathrm{WE}(\lambda_1)$ and $x^2\in\mathrm{WE}(\lambda_2)$ be Wardrop equilibria. Write
--   $$c^k_{i,p}=\tau_{i,p}(x^k)+\lambda_k\,g_{i,p}$$
--   for the priced costs at $x^k$.
--
--   **Statement.**
--
--   1. Suppose every path used by $x^2$ is cheapest for $c^1$, and every path used by $x^1$ is cheapest for $c^2$:
--   $$x^2_{i,p}>0\ \Rightarrow\ c^1_{i,p}\le c^1_{i,q},\qquad x^1_{i,p}>0\ \Rightarrow\ c^2_{i,p}\le c^2_{i,q}\qquad\text{for all }q\in\mathcal P_i .$$
--   Then
--   $$(\lambda_2-\lambda_1)\bigl(G(x^2)-G(x^1)\bigr)=-\bigl\langle\tau(x^2)-\tau(x^1),\,x^2-x^1\bigr\rangle .$$
--   2. In particular, the identity holds whenever $x^1$ and $x^2$ use the same set of paths.
--
--   This identity generalizes the full-support case. On every edge state of Section 5 it expresses the slope of the emission curve as the monotonicity residual of the travel times. For affine travel times $\tau(x)=Ax+b$ this residual is a quadratic form, so the emission curve is nonincreasing on each such piece whenever $A$ is positive semidefinite, even if $A$ is asymmetric.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25; Section 5, pp. 28-30 (equilibria on a fixed edge state move affinely in the price)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Exact emission–price identity for mutually compatible equilibria** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25, and
Section 5, pp. 28–30, where equilibria on a common edge state move affinely in `λ`). Let `τ` be
arbitrary and `g` a constant single externality. Write `c^k = τ(x_k) + λ_k g` for the priced costs at
`x_k ∈ WE(λ_k)`, `k = 1, 2`, and suppose that each equilibrium only uses paths that are cheapest for
the other: `x_{2,i,p} > 0 ⇒ c^1_{i,p} ≤ c^1_{i,q}` and `x_{1,i,p} > 0 ⇒ c^2_{i,p} ≤ c^2_{i,q}` for all
`q`. (This holds, e.g., when `x_1` and `x_2` have the same support.) Then
`(λ₂ − λ₁)(G(x₂) − G(x₁)) = −⟨τ(x₂) − τ(x₁), x₂ − x₁⟩`. In particular, the identity holds whenever
`x₁` and `x₂` use the same set of paths. -/
theorem lemma_4_1_compatible_support_identity (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ)
    (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow) (hx₁ : x₁ ∈ N.WE1 τ g0 l₁) (hx₂ : x₂ ∈ N.WE1 τ g0 l₂) :
    ((∀ (i : N.I) (p q : N.P i), 0 < x₂ ⟨i, p⟩ →
        τ x₁ ⟨i, p⟩ + l₁ * g0 ⟨i, p⟩ ≤ τ x₁ ⟨i, q⟩ + l₁ * g0 ⟨i, q⟩) →
      (∀ (i : N.I) (p q : N.P i), 0 < x₁ ⟨i, p⟩ →
        τ x₂ ⟨i, p⟩ + l₂ * g0 ⟨i, p⟩ ≤ τ x₂ ⟨i, q⟩ + l₂ * g0 ⟨i, q⟩) →
      (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) =
        -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip)) ∧
    ((∀ ip, 0 < x₁ ip ↔ 0 < x₂ ip) →
      (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) =
        -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip)) := by sorry

end CarbonPricingTraffic
