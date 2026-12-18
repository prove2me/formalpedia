-- Prove2me | Theorems.hex_ea.hex_7a.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_sandwich
-- name    : CarbonPricingTraffic.corollary_4_3_polynomial_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:51:01.340814+00:00
-- url     : https://prove2.me/theorems/ea7ae9bb-cf8c-5455-bd3e-3a2c591d6fbe
-- title:
--   Polynomial edge externalities: convex potential and the sandwich $\Psi\le G\le(d+1)\Psi$
-- statement:
--   Let $\delta_{e,k}\ge0$ be edge–path incidence weights with edge loads $\ell_e(x)=\sum_k\delta_{e,k}x_k$ on $\mathbb R^P_{\ge0}$. Let $K\subseteq[0,d]$ be a finite set of degrees and $a_{\kappa,e}\ge0$ coefficients, and consider the separable polynomial edge externalities $g_e(\ell)=\sum_{\kappa\in K}a_{\kappa,e}\,\ell^{\kappa}$, aggregated along paths:
--   $$
--   g_k(x)=\sum_{\kappa\in K}\sum_{e}\delta_{e,k}\,a_{\kappa,e}\,\ell_e(x)^{\kappa}.
--   $$
--   Let
--   $$
--   \Psi(x)=\sum_{\kappa\in K}\sum_e\frac{a_{\kappa,e}}{\kappa+1}\,\ell_e(x)^{\kappa+1}
--   $$
--   be the potential of eq. (9), and $G(x)=\sum_k g_k(x)\,x_k$ the total externality. Then:
--
--   1. $\Psi$ is a convex potential of $g$ on $\mathbb R^P_{\ge0}$;
--   2. every $x\ge0$ satisfies
--   $$
--   \Psi(x)\ \le\ G(x)\ \le\ (d+1)\,\Psi(x).
--   $$
--
--   This is the sandwich used in the proof of Corollary 4.3, statement 2, verified directly for separable externalities that are polynomial in the edge load. It is the hypothesis needed to apply [approximate monotonicity](p2m:theorem/84e26599-2924-55ba-b983-aed79d59f5ad) and [strict implementability on a price ray](p2m:theorem/f60d44d3-cbda-5709-8bcd-9449610ab909) to polynomial externalities.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.3 and its proof (pp. 23-24): eq. (9) and the inequality Ψ_j ≤ G_j ≤ (d_j + 1)Ψ_j, for separable externalities polynomial in the edge load (p. 23)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Polynomial edge externalities satisfy the sandwich of Corollary 4.3** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.3 and its proof,
pp. 23–24: separable externalities polynomial in the edge load). Let `δ_{e,k} ≥ 0` be edge–path
incidence weights with edge loads `ℓ_e(x) = ∑_k δ_{e,k} x_k`, let `K` be a finite set of degrees in
`[0, d]`, and let `a_{κ,e} ≥ 0`. For the path externalities
`g_k(x) = ∑_{κ ∈ K} ∑_e δ_{e,k} a_{κ,e} ℓ_e(x)^κ`, the function
`Ψ(x) = ∑_{κ ∈ K} ∑_e a_{κ,e}/(κ+1) · ℓ_e(x)^{κ+1}` (eq. (9)) is a convex potential of `g` on `ℝ^P_{≥0}`,
and with `G(x) = ∑_k g_k(x) x_k` every `x ≥ 0` satisfies `Ψ(x) ≤ G(x) ≤ (d + 1) Ψ(x)`. -/
theorem corollary_4_3_polynomial_sandwich {ι E : Type} [Fintype ι] [Fintype E] (δ : E → ι → ℝ)
    (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d)
    (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e) :
    IsConvexPotential (Set.Ici 0)
        (fun x : ι → ℝ => ∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1))
        (fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) ∧
      ∀ x ∈ Set.Ici (0 : ι → ℝ),
        (∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1) ≤
          ∑ k, (∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) * x k) ∧
        ∑ k, (∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) * x k ≤
          (d + 1) * ∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1) := by sorry

end CarbonPricingTraffic
