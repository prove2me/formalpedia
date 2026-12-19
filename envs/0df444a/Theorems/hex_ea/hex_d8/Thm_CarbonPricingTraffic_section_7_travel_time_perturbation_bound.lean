-- Prove2me | Theorems.hex_ea.hex_d8.Thm_CarbonPricingTraffic_section_7_travel_time_perturbation_bound
-- name    : CarbonPricingTraffic.section_7_travel_time_perturbation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:01:48.651484+00:00
-- url     : https://prove2.me/theorems/ead8f3c9-1478-5211-afb7-11142369d3cc
-- title:
--   Travel-time perturbation bound: |T(x) − T(x*)| ≤ A ‖λ − λ*‖_w + C ‖λ − λ*‖_w²
-- statement:
--   **A quantitative travel-time bound: total travel time is locally Lipschitz in the prices.**
--
--   Consider a traffic network with path flows $x\in\mathbb R^{\mathcal P}$ and a latency map $\tau$ that is, on the feasible flows,
--
--   1. $\mu$-strongly monotone ($\mu>0$): $\mu\|x-y\|^2\le\langle\tau(x)-\tau(y),x-y\rangle$;
--   2. $L_\tau$-Lipschitz ($L_\tau\ge0$): $\|\tau(x)-\tau(y)\|\le L_\tau\|x-y\|$.
--
--   There are $J$ externalities with constant factors $g_j$. Fix weights $w_j>0$ and set
--   $$\|v\|_w=\Bigl(\sum_j\frac{v_j^2}{w_j}\Bigr)^{1/2},\qquad C_w=\sum_jw_j\|g_j\|^2,\qquad K=\frac{\sqrt{C_w}}{\mu}.$$
--
--   Let $x^*$ be a Wardrop equilibrium of the priced game at prices $\lambda^*$, and $x$ one at prices $\lambda$. Write $s=\|\lambda-\lambda^*\|_w$. Then the total travel times $T(x)=\langle\tau(x),x\rangle$ and $T(x^*)=\langle\tau(x^*),x^*\rangle$ satisfy
--   $$|T(x)-T(x^*)|\le\bigl(L_\tau\|x^*\|+\|\tau(x^*)\|\bigr)K\,s+L_\tau K^2s^2 .$$
--
--   Together with any price-error estimate, the bound quantifies how far the congestion cost of the network is from its equilibrium value. For example, a linear rate $s_n\le q^ns_0$ yields geometric convergence of the total travel time.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g0`. Norms are Euclidean norms over all (commodity, path) pairs.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For a μ-strongly monotone, L_τ-Lipschitz latency map, constant externality factors g_j and weights w_j > 0, with K = √C_w / μ and s = ‖λ − λ*‖_w: if x, x* are Wardrop equilibria at λ, λ*, then |⟨τ(x),x⟩ − ⟨τ(x*),x*⟩| ≤ (L_τ ‖x*‖ + ‖τ(x*)‖) K s + L_τ K² s². -/
theorem section_7_travel_time_perturbation_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 ≤ Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (ls : J → ℝ) (xstar : N.Flow) (hxstar : xstar ∈ N.WE τ (Inst.constExt g0) ls)
    (l : J → ℝ) (x : N.Flow) (hx : x ∈ N.WE τ (Inst.constExt g0) l) :
    |∑ ip, τ x ip * x ip - ∑ ip, τ xstar ip * xstar ip| ≤
      (Lτ * Real.sqrt (∑ ip, xstar ip ^ 2) + Real.sqrt (∑ ip, τ xstar ip ^ 2)) *
          (Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) / μ) *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) +
        Lτ * (Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) / μ) ^ 2 *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ^ 2 := by sorry

end CarbonPricingTraffic
