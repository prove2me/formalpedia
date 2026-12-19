-- Prove2me | Theorems.hex_f0.hex_77.Thm_CarbonPricingTraffic_section_7_affine_direction_system
-- name    : CarbonPricingTraffic.section_7_affine_direction_system
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:59:22.132405+00:00
-- url     : https://prove2.me/theorems/f077d356-4ea7-5f83-9ead-66fee2ef736b
-- title:
--   Affine travel times: the linear system governing the equilibrium on a common support
-- statement:
--   In Section 5 of the source, a fixed edge state $\mathcal S$ (active support plus active function parts, (12)–(13), p. 29) turns the equilibrium conditions into linear constraints: the polyhedron $P(\mathcal S)$ of Lemma 5.3. On the resulting price interval $\Lambda(\mathcal S)$ of Lemma 5.4 (p. 30), the equilibrium is the affine interpolation (14). This result gives the path-based linear system that governs that movement for general, not necessarily separable, affine travel times, as Section 7 asks.
--
--   **Setting.** Consider commodities $i$ with path sets $\mathcal P_i$. The travel times are affine,
--
--   $$
--   \tau_p(x) = \sum_q A_{p,q}\, x_q + b_p ,
--   $$
--
--   for an arbitrary real matrix $A$. There is one pollutant with constant path factors $g_p$, and the priced cost at carbon price $\lambda$ is $c^\lambda_p(x) = \tau_p(x) + \lambda g_p$.
--
--   Let $x^1$ and $x^2$ be Wardrop equilibria at prices $\lambda_1$ and $\lambda_2$. Suppose they have the same tight support $S$, meaning that a path is cheapest for its commodity at $(\lambda_1, x^1)$ if and only if it is cheapest at $(\lambda_2, x^2)$.
--
--   **Claim.** The difference $\Delta = x^2 - x^1$ satisfies the following linear system.
--
--   1. **Conservation:** for every commodity $i$,
--   $$
--   \sum_{p \in \mathcal P_i} \Delta_p = 0 .
--   $$
--   2. **Support:** every path outside $S$ carries no flow in either equilibrium; in particular $\Delta_p = 0$ for $p \notin S$.
--   3. **Equal marginal cost on the support:** for paths $p, q \in S$ of the same commodity,
--   $$
--   (A\Delta)_p + (\lambda_2 - \lambda_1)\, g_p \;=\; (A\Delta)_q + (\lambda_2 - \lambda_1)\, g_q .
--   $$
--
--   Dividing by $\lambda_2 - \lambda_1$ shows that the rate of change $v = \Delta/(\lambda_2-\lambda_1)$ of the equilibrium solves a linear system. The unknowns are supported on $S$ and sum to zero within each commodity, and $(Av)_p + g_p$ is constant across each commodity's support paths. Computing the equilibrium path on a support interval therefore reduces to one linear solve per support. This is the path-based, non-separable counterpart of the linear program $(\mathrm{LP}_{\mathcal S})$ in the proof of Lemma 5.4.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, active supports (12)-(13), polyhedron P(S) and Lemma 5.3 (p. 29); Lemma 5.4, LP_S and (14) (p. 30); Section 7 (p. 40), extension of the algorithms beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Affine travel times: the linear system for the direction of the equilibrium on a support
interval** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, active supports (12)–(13), the polyhedron `P(S)` and Lemma 5.3, p. 29: for
a fixed edge state the equilibrium conditions are linear; Lemma 5.4 and (14), p. 30; Section 7,
p. 40, extending the algorithms beyond separable piecewise-affine travel times). Let
`τ_p(x) = ∑_q A_{p,q} x_q + b_p` with an arbitrary matrix `A`, constant externality factors
`g`, and let `x¹`, `x²` be Wardrop equilibria at prices `λ₁`, `λ₂` whose tight supports
(paths cheapest for their commodity) coincide; call this common support `S`. Then the
difference `Δ = x² − x¹` satisfies the linear system
1. (conservation) `∑_{p ∈ P_i} Δ_p = 0` for every commodity `i`;
2. (support) every path outside `S` carries no flow in either equilibrium, so `Δ_p = 0`;
3. (equal marginal cost on the support) for paths `p, q ∈ S` of the same commodity,
   `(A Δ)_p + (λ₂ − λ₁) g_p = (A Δ)_q + (λ₂ − λ₁) g_q`. -/
theorem section_7_affine_direction_system (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (x₁ x₂ : N.Flow) (l₁ l₂ : ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    x₁ ∈ N.WE1 τ g0 l₁ → x₂ ∈ N.WE1 τ g0 l₂ →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c l₂ x₂ ip ≤ c l₂ x₂ ⟨ip.1, q⟩)) →
    (∀ i : N.I, ∑ p : N.P i, (x₂ ⟨i, p⟩ - x₁ ⟨i, p⟩) = 0) ∧
    (∀ ip : N.Path, ¬ (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) →
      x₁ ip = 0 ∧ x₂ ip = 0) ∧
    (∀ (i : N.I) (p q : N.P i), (∀ r : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, r⟩) →
      (∀ r : N.P i, c l₁ x₁ ⟨i, q⟩ ≤ c l₁ x₁ ⟨i, r⟩) →
      ∑ r, A ⟨i, p⟩ r * (x₂ r - x₁ r) + (l₂ - l₁) * g0 ⟨i, p⟩ =
        ∑ r, A ⟨i, q⟩ r * (x₂ r - x₁ r) + (l₂ - l₁) * g0 ⟨i, q⟩) := by sorry

end CarbonPricingTraffic
