-- Prove2me | Theorems.hex_e3.hex_62.Thm_CarbonPricingTraffic_remark_4_1
-- name    : CarbonPricingTraffic.remark_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:22.369087+00:00
-- url     : https://prove2.me/theorems/e362f6c8-dc7b-587c-b82d-385b6d95a326
-- title:
--   Remark 4.1: weighted externality is monotone along scaled price vectors
-- statement:
--   Consider the routing model of Section 2 with a finite set $J$ of externality classes. The externality factors $g_{i,p,j}\ge0$ are constant, and the travel times $\tau$ have a convex potential $\Phi$. Fix weights $w_j\ge0$ and measure the weighted externality
--   $$
--   \tilde G(x)=\langle w,G(x)\rangle=\sum_{j\in J}w_j\,G_j(x),\qquad G_j(x)=\sum_{(i,p)}g_{i,p,j}\,x_{i,p}.
--   $$
--   Scale the price vector along $w$: for $\alpha\ge0$, use the price vector $\alpha w$.
--
--   **Remark 4.1.** For all $0\le\alpha_1<\alpha_2$ and Wardrop equilibria $x_1\in WE(\alpha_1 w)$ and $x_2\in WE(\alpha_2 w)$,
--   $$
--   \tilde G(x_1)\ \ge\ \tilde G(x_2)\qquad\text{and}\qquad\Phi(x_1)\le\Phi(x_2).
--   $$
--
--   This extends Lemma 4.1 to several classes. It is Lemma 4.1 applied to the weighted factors $\tilde g_{i,p}=\sum_j w_j g_{i,p,j}$, and it justifies a binary search for the scaling factor $\alpha$ when the classes are aggregated with fixed weights.
--
--   **Formalization Note.** The classes are a `Fintype` `J`, the constant externalities are `Inst.constExt g0`, and $WE(\alpha w)$ is `N.WE τ (Inst.constExt g0) (α₁ • w)`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Remark 4.1, p. 25 (following Lemma 4.1)

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Remark 4.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Remark 4.1, p. 25). Several externality classes with constant externality
factors `g_{i,p,j} ≥ 0` and weights `w_j ≥ 0`; weighted externality `G̃(x) = ⟨w, G(x)⟩`. If `τ` has a
convex potential `Φ`, then for any `0 ≤ α₁ < α₂` and Wardrop equilibria `x₁, x₂` with respect to
`c^{α₁ w}` and `c^{α₂ w}`, it holds `G̃(x₁) ≥ G̃(x₂)` and `Φ(x₁) ≤ Φ(x₂)`. -/
theorem remark_4_1 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (α₁ α₂ : ℝ) (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) (α₁ • w))
    (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) (α₂ • w)) :
    ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₂ ≤
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₁ ∧ Φ x₁ ≤ Φ x₂ := by sorry

end CarbonPricingTraffic
