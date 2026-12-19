-- Prove2me | Theorems.hex_e4.hex_d9.Thm_CarbonPricingTraffic_section_7_parallel_price_pass_through
-- name    : CarbonPricingTraffic.section_7_parallel_price_pass_through
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:34:53.938828+00:00
-- url     : https://prove2.me/theorems/e4d92a5a-f991-546c-a655-7b3058e7b55a
-- title:
--   Pass-through of a carbon price on parallel roads
-- statement:
--   This theorem quantifies how much of a carbon-price change is *passed through* to the travellers' equilibrium cost on a network of parallel roads, a first distributional question in the sense of Section 7 of the paper.
--
--   **Setting.** One commodity with demand $D>0$ chooses among parallel edges $e\in E$. Edge $e$ has a nondecreasing travel-time function $t_e$ and a constant emission factor $g_e$; no sign condition on $g_e$ is needed. At carbon price $\lambda$, edge $e$ costs $c^\lambda_e(x)=t_e(x_e)+\lambda g_e$. In a Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ all used edges have the same cost, the equilibrium cost $\pi(\lambda)$.
--
--   **Theorem.** Let $x_1\in\mathrm{WE}(\lambda_1)$ and $x_2\in\mathrm{WE}(\lambda_2)$ for arbitrary prices $\lambda_1,\lambda_2$, with equilibrium costs $\pi_1,\pi_2$. Then
--
--   1. some edge $r$ used by $x_1$ satisfies $\pi_2-\pi_1\le(\lambda_2-\lambda_1)\,g_r$;
--   2. some edge $r$ used by $x_2$ satisfies $(\lambda_2-\lambda_1)\,g_r\le\pi_2-\pi_1$.
--
--   In particular, for $\lambda_1\le\lambda_2$,
--   $$
--   (\lambda_2-\lambda_1)\min_{e\in\operatorname{supp}x_2}g_e\;\le\;\pi(\lambda_2)-\pi(\lambda_1)\;\le\;(\lambda_2-\lambda_1)\max_{e\in\operatorname{supp}x_1}g_e .
--   $$
--   So the cost increase per unit of price lies between the cleanest emission factor still in use after the change and the dirtiest one in use before. With $g\ge0$ this contains the [monotonicity of the equilibrium cost](p2m:theorem/e6329392-40e3-5975-8290-ae25bc6d8ee3). It also shows that the price is fully passed through, $\pi_2-\pi_1=(\lambda_2-\lambda_1)g$, whenever all used edges share the same emission factor $g$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40 (distributional effects of pricing); carbon pricing model, Section 1, p. 4, and Section 2, p. 9; parallel networks as in Section 5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Pass-through of a carbon price on parallel roads** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "distributional
effects of pricing"; carbon pricing as in Section 1, p. 4, and Section 2, p. 9; parallel networks
as in Section 5). One commodity with demand `D > 0` chooses among parallel edges `e ∈ E` with
nondecreasing travel times `t_e` and constant emission factors `g_e`. Let `x₁ ∈ WE(λ₁)`,
`x₂ ∈ WE(λ₂)` for arbitrary prices, and let `π_k = t_q(x_{k,q}) + λ_k g_q` be the equilibrium cost
(the cost of any edge `q` used by `x_k`). Then the change of the equilibrium cost is sandwiched
between the price change times an emission factor of an edge used after and of an edge used before:
1. some edge `r` used by `x₁` has `π₂ - π₁ ≤ (λ₂ - λ₁) g_r`;
2. some edge `r` used by `x₂` has `(λ₂ - λ₁) g_r ≤ π₂ - π₁`. -/
theorem section_7_parallel_price_pass_through {E : Type} [Fintype E] [Nonempty E] (D : ℝ)
    (hD : 0 < D) (t : E → ℝ → ℝ) (ht : ∀ e, Monotone (t e)) (g : E → ℝ) :
    let N : Inst := { I := Unit, P := fun _ => E, d := fun _ => D, d_pos := fun _ => hD }
    ∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow),
      x₁ ∈ N.WE1 (fun x ip => t ip.2 (x ip)) (fun ip => g ip.2) l₁ →
      x₂ ∈ N.WE1 (fun x ip => t ip.2 (x ip)) (fun ip => g ip.2) l₂ →
      ∀ p q : E, 0 < x₁ ⟨(), p⟩ → 0 < x₂ ⟨(), q⟩ →
        (∃ r : E, 0 < x₁ ⟨(), r⟩ ∧
          (t q (x₂ ⟨(), q⟩) + l₂ * g q) - (t p (x₁ ⟨(), p⟩) + l₁ * g p) ≤ (l₂ - l₁) * g r) ∧
        (∃ r : E, 0 < x₂ ⟨(), r⟩ ∧
          (l₂ - l₁) * g r ≤ (t q (x₂ ⟨(), q⟩) + l₂ * g q) - (t p (x₁ ⟨(), p⟩) + l₁ * g p)) := by sorry

end CarbonPricingTraffic
