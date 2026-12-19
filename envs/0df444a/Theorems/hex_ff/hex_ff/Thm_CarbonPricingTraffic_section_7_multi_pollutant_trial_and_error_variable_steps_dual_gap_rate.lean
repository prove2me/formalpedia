-- Prove2me | Theorems.hex_ff.hex_ff.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_variable_steps_dual_gap_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_variable_steps_dual_gap_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:03:04.797554+00:00
-- url     : https://prove2.me/theorems/ffff687f-eef2-53e6-b39a-be734b1db163
-- title:
--   Trial-and-error pricing with variable steps: monotone dual ascent and dual gap
-- statement:
--   This result reads multi-pollutant trial-and-error pricing with variable step sizes as projected gradient ascent on the regulator's dual function. It gives monotone ascent and a dual-gap bound in terms of the accumulated step length.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), and let $\Phi$ be a convex potential of $\tau$. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. The dual function of the emission-constrained potential minimization is
--   $$\psi(\lambda)=\inf_{y\in F}\Bigl(\Phi(y)+\sum_j\lambda_jG_j(y)\Bigr)-\sum_j\lambda_jB_j ,\qquad \lambda\in\mathbb R^J .$$
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Run the projected update with steps $\alpha_k>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha_k\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   If $2\alpha_kC\le\mu$ for every $k$, then:
--
--   1. the dual values are nondecreasing: $\psi(\lambda^n)\le\psi(\lambda^{n+1})$ for all $n$;
--   2. for every price vector $s\ge0$ and every $n\ge0$,
--   $$\Bigl(\sum_{k=0}^{n-1}\alpha_k\Bigr)\bigl(\psi(s)-\psi(\lambda^n)\bigr)\ \le\ \tfrac12\,\|\lambda^0-s\|^2 .$$
--
--   Taking $s$ to be a maximizer of $\psi$ over $\lambda\ge0$ (for instance the price part $\lambda^*$ of a market equilibrium) shows that the dual gap after $n$ rounds is at most $\|\lambda^0-\lambda^*\|^2/(2\sum_{k<n}\alpha_k)$. It tends to $0$ whenever $\sum_k\alpha_k=\infty$, so the regulator may shrink the steps, for example after an inaccurate estimate of $\mu$ or $C$, without losing convergence of the dual values. Here $\psi(\lambda)$ is the minimal potential value under price $\lambda$, corrected by the cost of the budgets, so $\psi$ is the Lagrangian dual of minimizing $\Phi$ over $F$ subject to $G_j\le B_j$. The bound needs no equilibrium assumption and no strong response modulus. With constant steps it is the constant-step dual-gap rate.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The infimum is `sInf` of the image of $F$. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Trial-and-error pricing with variable steps `α_k` as projected dual gradient ascent: if `2 α_k C ≤ μ` for all `k`, the dual function `ψ(λ) = inf_F (Φ + λ·G) − λ·B` is nondecreasing along the iterates, and `(∑_{k<n} α_k) (ψ(s) − ψ(λⁿ)) ≤ ‖λ⁰ − s‖² / 2` for every `s ≥ 0` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_variable_steps_dual_gap_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, 2 * α k * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    (∀ n : ℕ, ψ (lam n) ≤ ψ (lam (n + 1))) ∧
    ∀ s : J → ℝ, (∀ j, 0 ≤ s j) → ∀ n : ℕ,
      (∑ k ∈ Finset.range n, α k) * (ψ s - ψ (lam n)) ≤ (∑ j, (lam 0 j - s j) ^ 2) / 2 := by sorry

end CarbonPricingTraffic
