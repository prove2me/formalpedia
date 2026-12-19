-- Prove2me | Theorems.hex_f5.hex_2d.Thm_CarbonPricingTraffic_section_7_affine_generalized_cost_affine
-- name    : CarbonPricingTraffic.section_7_affine_generalized_cost_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:15:21.158674+00:00
-- url     : https://prove2.me/theorems/f52d3653-3247-5817-83bd-38c3b3551d1d
-- title:
--   Non-separable affine travel times: total generalized cost (travel time + carbon charges) is affine in the price on every support class
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the total generalized cost of the equilibrium, i.e. travel time plus carbon charges, moves linearly in the carbon price as long as the set of cheapest paths does not change. The convex curvature of total travel time and the concave curvature of carbon revenue cancel exactly.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. It need not be symmetric. Let $g$ be constant externality factors and let $c^\lambda_p(x)=\tau_p(x)+\lambda g_p$ be the priced cost. For each price $\lambda$ let $x(\lambda)$ be the unique Wardrop equilibrium. Let $S(\lambda)$ be its tight support, the set of paths that are cheapest for their commodity under $c^\lambda$ at $x(\lambda)$. Define the total generalized cost
--   $$C(\lambda)=\sum_{p\in P}\bigl(\tau_p(x(\lambda))+\lambda g_p\bigr)\,x_p(\lambda)=\Theta(\lambda)+\lambda\,G\bigl(x(\lambda)\bigr),$$
--   the total travel time plus the carbon revenue.
--
--   Then there is a family $F$ of at most $2^{|P|}$ path sets containing every $S(\lambda)$, $\lambda\ge0$, such that for each $S_0\in F$ and all prices $\lambda_1,\lambda_2\ge0$ with $S(\lambda_1)=S(\lambda_2)=S_0$ and every $\mu\in[0,1]$,
--   $$C\bigl(\mu\lambda_1+(1-\mu)\lambda_2\bigr)=\mu\,C(\lambda_1)+(1-\mu)\,C(\lambda_2).$$
--
--   On each support class, total travel time is a convex quadratic and carbon revenue a concave quadratic in the price, with opposite leading coefficients $\pm\langle\beta,A\beta\rangle$. So the generalized cost is affine there: the generalized cost $C$ is piecewise linear in the price, with at most $2^{|P|}$ linear pieces. This holds even though neither $\Theta$ nor $\lambda G$ is.
--
--   **Formalization Note.** The support classes are those of the platform theorem `section_7_affine_strictly_monotone_curve`. A class may be a single price, in which case the statement is trivial on it.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: parametrized cost c^λ (p. 9); Section 6.2 (p. 36); Lemma 5.4 and (14) (p. 30); Section 7 (p. 40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: on every support class the total
generalized cost is affine in the price** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing
in Traffic Networks, arXiv:2508.09280v2: the parametrized cost `c^λ_{i,p}(x) = τ_{i,p}(x) + λ g_{i,p}`,
p. 9; Section 6.2, p. 36, total emission and total travel time as functions of the price; Lemma 5.4
and (14), p. 30; Section 7, p. 40, extending the algorithms beyond separable piecewise-affine travel
times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for
every nonzero `z`; `A` need not be symmetric) and constant externality factors `g`. Let `x(λ)` be the
unique Wardrop equilibrium at price `λ`, `S(λ)` its tight support, and
`C(λ) = ∑_p (τ_p(x(λ)) + λ g_p) x_p(λ)` the total generalized (priced) cost. Then there is a family
`F` of at most `2^|P|` path sets containing every `S(λ)`, `λ ≥ 0`, such that for each `S₀ ∈ F`,
`C` is affine on the convex price set `{λ ≥ 0 | S(λ) = S₀}`:
`C(μ λ₁ + (1 − μ) λ₂) = μ C(λ₁) + (1 − μ) C(λ₂)`. -/
theorem section_7_affine_generalized_cost_affine (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
      let S : ℝ → Set N.Path := fun l =>
        {ip | ∀ q : N.P ip.1, c l (xf l) ip ≤ c l (xf l) ⟨ip.1, q⟩}
      let C : ℝ → ℝ := fun l => ∑ p, (τ (xf l) p + l * g0 p) * xf l p
      ∃ F : Finset (Set N.Path), F.card ≤ 2 ^ Fintype.card N.Path ∧
        (∀ l, 0 ≤ l → S l ∈ F) ∧
        ∀ S₀ ∈ F, ∀ l₁ l₂ μ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ μ → μ ≤ 1 → S l₁ = S₀ → S l₂ = S₀ →
          C (μ * l₁ + (1 - μ) * l₂) = μ * C l₁ + (1 - μ) * C l₂ := by sorry

end CarbonPricingTraffic
