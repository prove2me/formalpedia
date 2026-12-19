-- Prove2me | Theorems.hex_f1.hex_da.Thm_CarbonPricingTraffic_section_5_2_two_roads_minimal_price
-- name    : CarbonPricingTraffic.section_5_2_two_roads_minimal_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:34:34.689535+00:00
-- url     : https://prove2.me/theorems/f1dafa1a-c451-5613-b64a-b18556405592
-- title:
--   Two parallel affine roads: closed-form equilibrium curve and minimal price
-- statement:
--   Theorem 5.2 computes, for a feasible budget $B$, the minimal price $\lambda$ whose equilibrium respects $B$, by binary search along the equilibrium curve. For two parallel affine roads (the setting of Example 3.1), the curve and the minimal price have closed forms.
--
--   One commodity with demand $D>0$ chooses between
--
--   1. a **polluting** road with travel time $a_1z+b_1$ and emission factor $g_1$, and
--   2. a **cleaner** road with travel time $a_2z+b_2$ and emission factor $g_2<g_1$,
--
--   where $a_1,a_2>0$. Let $\Delta=g_1-g_2$ and $K(\lambda)=b_2-b_1+a_2D-\lambda\Delta$. Then:
--
--   1. **(equilibrium curve)** for every price $\lambda$, Wardrop equilibria exist, and every equilibrium puts
--   $$x_1(\lambda)=\max\Bigl\{0,\ \min\Bigl\{D,\ \frac{K(\lambda)}{a_1+a_2}\Bigr\}\Bigr\}$$
--   on the polluting road;
--   2. **(minimal price)** for every budget $B$ with $g_2D\le B<g_1D$, the least price $\lambda\ge0$ at which some equilibrium has total emission at most $B$ is
--   $$\lambda^*(B)=\max\Bigl\{0,\ \frac{b_2-b_1+a_2D-(a_1+a_2)\,\frac{B-g_2D}{\Delta}}{\Delta}\Bigr\}.$$
--
--   The equilibrium curve has at most three affine pieces, and the minimal price is affine in the budget until it hits $0$. Budgets $B<g_2D$ are infeasible. Budgets $B\ge g_1D$ are met at price $0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.2, p. 32 (minimal price implementing a feasible budget); Theorem 5.1, p. 26 (equilibrium curve); Example 3.1, p. 11 (two parallel edges)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Theorem 5.2 in closed form for two parallel affine roads** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.2, p. 32: "For a feasible
budget B, the minimum price λ with G(x(λ)) ≤ B can be found in polynomial time"; Example 3.1, p. 11,
two parallel edges). One commodity with demand `D > 0` chooses between a road with travel time
`a₁ z + b₁` and emission factor `g₁` and a road with travel time `a₂ z + b₂` and emission factor
`g₂ < g₁` (`a₁, a₂ > 0`). Put `Δ = g₁ − g₂` and `K(λ) = b₂ − b₁ + a₂ D − λ Δ`. Then:
1. for every price `λ`, Wardrop equilibria exist and every equilibrium puts
   `max 0 (min D (K(λ)/(a₁ + a₂)))` on the polluting road;
2. for every budget `B` with `g₂ D ≤ B < g₁ D`, the minimal price `λ ≥ 0` admitting an equilibrium
   with total emission at most `B` is
   `max 0 ((b₂ − b₁ + a₂ D − (a₁ + a₂)(B − g₂ D)/Δ)/Δ)`. -/
theorem section_5_2_two_roads_minimal_price (a₁ a₂ b₁ b₂ g₁ g₂ D : ℝ) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hg : g₂ < g₁) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => D, d_pos := fun _ => hD }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then a₁ * x ⟨(), 0⟩ + b₁ else a₂ * x ⟨(), 1⟩ + b₂
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then g₁ else g₂
    (∀ l : ℝ, (N.WE1 τ g0 l).Nonempty ∧ ∀ x ∈ N.WE1 τ g0 l,
      x ⟨(), 0⟩ = max 0 (min D ((b₂ - b₁ + a₂ * D - l * (g₁ - g₂)) / (a₁ + a₂)))) ∧
    ∀ B : ℝ, g₂ * D ≤ B → B < g₁ * D →
      IsLeast {l : ℝ | 0 ≤ l ∧ ∃ x ∈ N.WE1 τ g0 l, N.G1 g0 x ≤ B}
        (max 0 ((b₂ - b₁ + a₂ * D - (a₁ + a₂) * ((B - g₂ * D) / (g₁ - g₂))) / (g₁ - g₂))) := by sorry

end CarbonPricingTraffic
