-- Prove2me | Theorems.hex_e6.hex_32.Thm_CarbonPricingTraffic_section_7_parallel_equilibrium_cost_monotone
-- name    : CarbonPricingTraffic.section_7_parallel_equilibrium_cost_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:29:17.215478+00:00
-- url     : https://prove2.me/theorems/e6329392-40e3-5975-8290-ae25bc6d8ee3
-- title:
--   On parallel roads the equilibrium cost is nondecreasing in the carbon price
-- statement:
--   Section 7 of the paper names the *distributional effects* of pricing as a natural next step. This theorem settles the most basic distributional question for networks of parallel roads: before any recycling of revenue, can a carbon price leave the travellers better off? On parallel roads it cannot.
--
--   **Setting.** One commodity with demand $D>0$ chooses among parallel edges $e\in E$. Edge $e$ has a nondecreasing travel-time function $t_e$ and a constant emission factor $g_e\ge0$. At carbon price $\lambda$, a traveller on edge $e$ pays the generalized cost
--   $$
--   c^\lambda_e(x)=t_e(x_e)+\lambda\,g_e ,
--   $$
--   and $\mathrm{WE}(\lambda)$ is the set of Wardrop equilibria for these costs. In an equilibrium all used edges have the same cost, the *equilibrium cost* $\pi(\lambda)$.
--
--   **Theorem.** Let $\lambda_1\le\lambda_2$, $x_1\in\mathrm{WE}(\lambda_1)$ and $x_2\in\mathrm{WE}(\lambda_2)$. For every edge $p$ used by $x_1$ and every edge $q$ used by $x_2$,
--   $$
--   t_p(x_{1,p})+\lambda_1g_p\;\le\;t_q(x_{2,q})+\lambda_2g_q ,
--   $$
--   i.e. $\pi(\lambda_1)\le\pi(\lambda_2)$: the equilibrium cost is nondecreasing in the carbon price.
--
--   So on parallel networks a carbon price is a pure burden on the travellers: their total time-plus-payment cost can only rise. Any welfare gain must come from the reduced externality or from redistributing the revenue. The travel-time part alone may still fall, as in the double-dividend examples. In networks with Braess-type structure the generalized cost can decrease, cf. the paper's Example 6.1.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40 (distributional effects of pricing); carbon pricing model of Section 1, p. 4, and Section 2, p. 9; parallel networks as in Section 5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **On parallel networks a carbon price never lowers the equilibrium cost of the travellers**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40: "distributional effects of pricing are natural next steps"; carbon pricing as in
Section 1, p. 4, with the parallel-edge networks of Section 5). One commodity with demand `D > 0`
chooses among parallel edges `e ∈ E` with nondecreasing travel times `t_e` and constant emission
factors `g_e ≥ 0`. If `λ₁ ≤ λ₂`, `x₁ ∈ WE(λ₁)` and `x₂ ∈ WE(λ₂)`, then the equilibrium cost (travel
time plus carbon payment) at `λ₁` is at most that at `λ₂`: for every edge `p` used by `x₁` and every
edge `q` used by `x₂`, `t_p(x₁_p) + λ₁ g_p ≤ t_q(x₂_q) + λ₂ g_q`. -/
theorem section_7_parallel_equilibrium_cost_monotone {E : Type} [Fintype E] [Nonempty E] (D : ℝ)
    (hD : 0 < D) (t : E → ℝ → ℝ) (ht : ∀ e, Monotone (t e)) (g : E → ℝ) (hg : ∀ e, 0 ≤ g e) :
    let N : Inst := { I := Unit, P := fun _ => E, d := fun _ => D, d_pos := fun _ => hD }
    ∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow), l₁ ≤ l₂ →
      x₁ ∈ N.WE1 (fun x ip => t ip.2 (x ip)) (fun ip => g ip.2) l₁ →
      x₂ ∈ N.WE1 (fun x ip => t ip.2 (x ip)) (fun ip => g ip.2) l₂ →
      ∀ p q : E, 0 < x₁ ⟨(), p⟩ → 0 < x₂ ⟨(), q⟩ →
        t p (x₁ ⟨(), p⟩) + l₁ * g p ≤ t q (x₂ ⟨(), q⟩) + l₂ * g q := by sorry

end CarbonPricingTraffic
