-- Prove2me | Theorems.hex_fa.hex_2a.Thm_CarbonPricingTraffic_theorem_4_2_card_factor
-- name    : CarbonPricingTraffic.theorem_4_2_card_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:25:21.116466+00:00
-- url     : https://prove2.me/theorems/fa2aa36f-7410-5c4d-9389-7878feb9127f
-- title:
--   Theorem 4.2 with relaxation factor $|J|$
-- statement:
--   Assume the travel times $\tau$ and the externality functions $(g_j)_{j\in J}$ have convex potentials $\Phi$ and $(\Psi_j)_j$, and that each $g_j$ is $(\alpha_j,\beta_j)$-smooth. Let $J$ be nonempty, and let $y\in F$ strictly respect a budget vector $B\ge0$, i.e. $G_j(y)<B_j$ for all $j$. Then
--   $$
--   U=\sum_{j\in J}\frac{G_j(y)}{B_j}<|J|,
--   $$
--   and the budget vector
--   $$
--   B'=\Big(|J|\cdot\frac{\alpha_j}{1-\beta_j}\cdot B_j\Big)_{j\in J}
--   $$
--   is strictly implementable. That is, there are prices $\lambda\ge0$ with $\mathrm{WE}(\lambda)\neq\emptyset$ such that every equilibrium respects $B'$.
--
--   This makes precise the remark before Theorem 4.2 in the source: the theorem provides prices under an additional relaxation factor of $|J|$, independent of the strictly respecting flow $y$. For a single externality class the extra factor is $1$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 24, paragraph before Theorem 4.2 ('additional relaxation factor of |J|') and Theorem 4.2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Theorem 4.2 with relaxation factor `|J|`** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, p. 24, paragraph before Theorem 4.2: "in the case of
multiple externalities it provides prices under an additional relaxation factor of `|J|`"). Assume `τ`
and `g` have convex potentials `Φ` and `(Ψ_j)_j`, each `g_j` is `(α_j, β_j)`-smooth, and `y` is a
feasible flow strictly respecting a budget `B ≥ 0`, with `J` nonempty. Then
`U = ∑_j G_j(y)/B_j < |J|`, and the budget `(|J| · α_j/(1 − β_j) · B_j)_j` is strictly
implementable. -/
theorem theorem_4_2_card_factor (N : Inst) {J : Type} [Fintype J] [Nonempty J]
    (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (Φ : N.Flow → ℝ) (Ψ : J → N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) :
    ∑ j, Inst.totalExt g j y / B j < (Fintype.card J : ℝ) ∧
    N.StrictlyImplementable τ g (fun j => (Fintype.card J : ℝ) * (α j / (1 - β j)) * B j) := by sorry

end CarbonPricingTraffic
