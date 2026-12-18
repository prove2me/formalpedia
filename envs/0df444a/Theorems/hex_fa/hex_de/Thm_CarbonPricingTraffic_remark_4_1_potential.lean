-- Prove2me | Theorems.hex_fa.hex_de.Thm_CarbonPricingTraffic_remark_4_1_potential
-- name    : CarbonPricingTraffic.remark_4_1_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:03:34.305402+00:00
-- url     : https://prove2.me/theorems/fade255d-2a2c-505e-a5ff-a628eb8691e0
-- title:
--   Remark 4.1 for non-constant externalities: the weighted externality potential is monotone along a price ray
-- statement:
--   Consider a traffic network with a finite set $J$ of externality classes. Let the travel times $\tau$ have a convex potential $\Phi$, and let each externality function $g_j$ (not necessarily constant) have a convex potential $\Psi_j$ on the set $F$ of feasible flows. Fix weights $w\in\mathbb R^J_{\ge0}$ and consider prices along the ray $\alpha w$, $\alpha\ge0$, i.e. the priced cost $c^{\alpha w}=\tau+\alpha\sum_j w_j g_j$.
--
--   If $0\le\alpha_1<\alpha_2$, $x_1\in\mathrm{WE}(\alpha_1 w)$ and $x_2\in\mathrm{WE}(\alpha_2 w)$, then
--   $$
--   \sum_{j\in J}w_j\Psi_j(x_2)\ \le\ \sum_{j\in J}w_j\Psi_j(x_1)\qquad\text{and}\qquad\Phi(x_1)\ \le\ \Phi(x_2).
--   $$
--
--   Remark 4.1 of the source states this for constant externality factors, where $\Psi_j=G_j$ and the left quantity is the weighted total externality $\tilde G=\langle w,G\rangle$. The statement here covers non-constant externalities, where the weighted total externality itself need not be monotone (Example 4.3) but the weighted externality potential is.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Remark 4.1 (p. 25), generalized to externalities with convex potentials; cf. Example 4.3 (p. 26)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Remark 4.1 for non-constant externalities** (generalization of Remark 4.1 of Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 25). Let `τ` have a
convex potential `Φ` and let every externality function `g_j` have a convex potential `Ψ_j`. Fix
weights `w ∈ ℝ^J_{≥0}` and scale the price vector along `w`. For `0 ≤ α₁ < α₂` and Wardrop equilibria
`x₁ ∈ WE(α₁ w)`, `x₂ ∈ WE(α₂ w)`, the weighted externality potential `∑_j w_j Ψ_j` does not increase
and the travel-time potential `Φ` does not decrease:
`∑_j w_j Ψ_j(x₂) ≤ ∑_j w_j Ψ_j(x₁)` and `Φ(x₁) ≤ Φ(x₂)`. -/
theorem remark_4_1_potential (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g : J → N.Flow → N.Flow)
    (Ψ : J → N.Flow → ℝ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (α₁ α₂ : ℝ) (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ g (α₁ • w)) (hx₂ : x₂ ∈ N.WE τ g (α₂ • w)) :
    ∑ j, w j * Ψ j x₂ ≤ ∑ j, w j * Ψ j x₁ ∧ Φ x₁ ≤ Φ x₂ := by sorry

end CarbonPricingTraffic
