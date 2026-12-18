-- Prove2me | Theorems.hex_e4.hex_85.Thm_CarbonPricingTraffic_equilibrium_constant_tail
-- name    : CarbonPricingTraffic.equilibrium_constant_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:21:18.671145+00:00
-- url     : https://prove2.me/theorems/e485bb71-99f2-5b54-b90e-43e86a00a493
-- title:
--   Equilibria beyond $\lambda_{\max}$ stay equilibria at all larger prices
-- statement:
--   Let $G=(V,E)$ be a Section 5 network: commodities $i\in I$ with demands $d_i>0$, separable, continuous, strictly increasing, piecewise affine travel times $\tau_e$, and edge charges $g_e\ge0$. Write $g_p=\sum_{e\in p}g_e$ for the externality of a path $p$, and $WE(\lambda)$ for the set of Wardrop equilibria for the priced costs $c^\lambda_p(x)=\sum_{e\in p}\tau_e(x_e)+\lambda g_p$.
--
--   **Claim.** Assume every charge $g_e$ is an integer, and let
--   $$
--   \hat\lambda=\sum_{e\in E}\tau_e\Big(\sum_{i\in I}d_i\Big).
--   $$
--   If $t_0>\hat\lambda$ and $x\in WE(t_0)$, then
--   $$
--   x\in WE(t)\qquad\text{for every }t\ge t_0 .
--   $$
--
--   This is the last part of the equilibrium curve in Theorem 5.1. Beyond the threshold, equilibria use only minimum-externality paths. Raising the price adds the same amount to all such paths of a commodity, so the curve $\lambda\mapsto x(\lambda)$ can be taken constant on $[t_0,\infty)$.
--
--   **Formalization Note.** The paper's threshold is $\lambda_{\max}=Q\sum_e\tau_e(D)+1$, where $Q$ is the product of the denominators of the $g_e$. Here the charges are assumed integral ($Q=1$), as after scaling. Every $t_0>\hat\lambda$ is admitted, which covers $t_0=\lambda_{\max}$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1, p. 30 (definition of λmax via Corollary 3.1 and the constant last part of the curve)

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- The last part of the equilibrium curve (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1, p. 30: "for `λ ≥ λmax` only
paths with minimal externality are used in an equilibrium. On minimum-externality paths, increasing
the price adds the same cost to every such path of a commodity. Hence, any equilibrium at `λmax`
remains an equilibrium for all larger prices, and we can choose `x(λ)` to be constant on
`[λmax, ∞)`"), with the charges `g_e` scaled to integers (so `Q = 1`). If every `g_e` is an
integer and `t₀ > ∑_e τ_e(∑_i d_i)`, then every `x ∈ WE(t₀)` lies in `WE(t)` for every `t ≥ t₀`. -/
theorem equilibrium_constant_tail (N : PANetwork) (hN : N.WellFormed) (hint : ∀ e, ∃ n : ℤ, N.ext e = n)
    (t₀ : ℝ) (ht₀ : ∑ e, N.travelCost e (∑ i, N.dem i) < t₀) (x : N.PFlow)
    (hx : x ∈ N.WEq hN t₀) (t : ℝ) (ht : t₀ ≤ t) : x ∈ N.WEq hN t := by sorry

end CarbonPricingTraffic
