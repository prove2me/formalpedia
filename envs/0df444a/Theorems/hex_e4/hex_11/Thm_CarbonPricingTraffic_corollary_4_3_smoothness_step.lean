-- Prove2me | Theorems.hex_e4.hex_11.Thm_CarbonPricingTraffic_corollary_4_3_smoothness_step
-- name    : CarbonPricingTraffic.corollary_4_3_smoothness_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:02.837753+00:00
-- url     : https://prove2.me/theorems/e411281c-2db2-5b95-be46-2c8769fe1ba0
-- title:
--   Corollary 4.3 (proof): sums of homogeneous potentials are $(1,\beta(d))$-smooth
-- statement:
--   Let $K$ be a finite set of degrees with $0\le\kappa\le d$ for every $\kappa\in K$, and let $x,y\in\mathbb R^P$ be two flows. For each $\kappa\in K$, let $\Psi^{[\kappa]}$ be a potential of $g^{[\kappa]}$ satisfying, for all $s>0$:
--
--   1. the first-order convexity inequality $\Psi^{[\kappa]}(s y)\ge\Psi^{[\kappa]}(x)+\langle g^{[\kappa]}(x),s y-x\rangle$;
--   2. homogeneity of degree $\kappa+1$: $\Psi^{[\kappa]}(s y)=s^{\kappa+1}\Psi^{[\kappa]}(y)$.
--
--   Assume moreover Euler's identity $\langle g^{[\kappa]}(z),z\rangle=(\kappa+1)\Psi^{[\kappa]}(z)$ for $z\in\{x,y\}$, and $\Psi^{[\kappa]}(x)\ge0$. Let $\beta(0)=0$ and $\beta(\kappa)=\kappa/(\kappa+1)^{(\kappa+1)/\kappa}$ for $\kappa>0$. Then for each $\kappa\in K$
--   $$
--   \langle g^{[\kappa]}(x),y\rangle\le\langle g^{[\kappa]}(y),y\rangle+\beta(\kappa)\,\langle g^{[\kappa]}(x),x\rangle,
--   $$
--   and for $g=\sum_{\kappa\in K}g^{[\kappa]}$
--   $$
--   \langle g(x),y\rangle\le\langle g(y),y\rangle+\beta(d)\,\langle g(x),x\rangle .
--   $$
--
--   This is the derivation of $(1,\beta(d_j))$-smoothness in the proof of Corollary 4.3, statement 1. Together with Theorem 3.4, it yields implementability of the budget $B'=(B_j/(1-\beta(d_j)))_j$.
--
--   **Formalization Note** The exponent of $\beta$ follows the platform definition `betaFn`, which uses $(d+1)/d$ in place of the printed $d+1/d$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Corollary 4.3, statement 1, p. 23

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **The smoothness step in the proof of Corollary 4.3, statement 1** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 23). Let `K` be a
finite set of degrees `deg κ ∈ [0, d]`, and for each `κ ∈ K` let `Ψ^[κ]` be a potential of
`g^[κ]` satisfying, at the flows `x, y`:
* the first-order convexity inequality `Ψ^[κ](s y) ≥ Ψ^[κ](x) + ⟨g^[κ](x), s y − x⟩` (`s > 0`),
* homogeneity of degree `κ + 1`: `Ψ^[κ](s y) = s^{κ+1} Ψ^[κ](y)` (`s > 0`),
* Euler's identity `⟨g^[κ](z), z⟩ = (κ + 1) Ψ^[κ](z)` for `z = x, y`, and `Ψ^[κ](x) ≥ 0`.
Then `⟨g^[κ](x), y⟩ ≤ ⟨g^[κ](y), y⟩ + β(κ) ⟨g^[κ](x), x⟩` for every `κ ∈ K`, and summing,
`g = ∑_κ g^[κ]` satisfies `⟨g(x), y⟩ ≤ ⟨g(y), y⟩ + β(d) ⟨g(x), x⟩`. -/
theorem corollary_4_3_smoothness_step {P κs : Type} [Fintype P] (K : Finset κs) (deg : κs → ℝ)
    (d : ℝ) (Ψk : κs → (P → ℝ) → ℝ) (gk : κs → (P → ℝ) → (P → ℝ)) (x y : P → ℝ)
    (hdeg : ∀ κ ∈ K, 0 ≤ deg κ ∧ deg κ ≤ d)
    (hgrad : ∀ κ ∈ K, ∀ s : ℝ, 0 < s → Ψk κ x + gk κ x ⬝ᵥ (s • y - x) ≤ Ψk κ (s • y))
    (hhom : ∀ κ ∈ K, ∀ s : ℝ, 0 < s → Ψk κ (s • y) = s ^ (deg κ + 1) * Ψk κ y)
    (heulx : ∀ κ ∈ K, gk κ x ⬝ᵥ x = (deg κ + 1) * Ψk κ x)
    (heuly : ∀ κ ∈ K, gk κ y ⬝ᵥ y = (deg κ + 1) * Ψk κ y)
    (hΨx : ∀ κ ∈ K, 0 ≤ Ψk κ x) :
    (∀ κ ∈ K, gk κ x ⬝ᵥ y ≤ gk κ y ⬝ᵥ y + betaFn (deg κ) * (gk κ x ⬝ᵥ x)) ∧
    (∑ κ ∈ K, gk κ x) ⬝ᵥ y ≤ (∑ κ ∈ K, gk κ y) ⬝ᵥ y + betaFn d * ((∑ κ ∈ K, gk κ x) ⬝ᵥ x) := by sorry

end CarbonPricingTraffic
