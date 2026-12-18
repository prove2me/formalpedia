-- Prove2me | Theorems.hex_de.hex_f5.Thm_CarbonPricingTraffic_lemma_4_1_multi
-- name    : CarbonPricingTraffic.lemma_4_1_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:44:02.094813+00:00
-- url     : https://prove2.me/theorems/def57852-d16c-580f-837f-7643319df7a2
-- title:
--   Lemma 4.1 for price vectors: $\sum_j(\lambda^2_j-\lambda^1_j)(G_j(x^2)-G_j(x^1))\le0$
-- statement:
--   Let the travel time function $\tau$ have a convex potential $\Phi$, and let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$. Let $\lambda^1,\lambda^2\in\mathbb R^J_{\ge0}$ be price vectors with Wardrop equilibria $x^1\in\mathrm{WE}(\lambda^1)$ and $x^2\in\mathrm{WE}(\lambda^2)$. Then:
--
--   1. the total externalities depend monotonically decreasingly on the price vector:
--   $$
--   \sum_{j\in J}\bigl(\lambda^2_j-\lambda^1_j\bigr)\bigl(G_j(x^2)-G_j(x^1)\bigr)\le0 ;
--   $$
--   2. if $\lambda^1$ and $\lambda^2$ differ only in one class $j$, with $\lambda^1_j<\lambda^2_j$, then $G_j(x^2)\le G_j(x^1)$.
--
--   Lemma 4.1 is the case $|J|=1$, and Remark 4.1 the case of price vectors on a ray $\alpha\cdot w$. Statement 1 says that the map $\lambda\mapsto G(x(\lambda))$ is a monotone operator with a negative sign. Raising the price of one class never increases that class's total externality, although it may increase the externalities of other classes.
--
--   **Formalization Note.** Constant externalities are `Inst.constExt g0`; signs of $g$ are not needed.
-- source:
--   Multi-class generalization of Lemma 4.1 and Remark 4.1 (p. 25) of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Lemma 4.1 for price vectors** (multi-class version of Lemma 4.1 and Remark 4.1, p. 25, of
Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2). Let `τ` have a convex potential and let the externalities be constant. For
price vectors `λ¹, λ² ≥ 0` and Wardrop equilibria `x¹ ∈ WE(λ¹)`, `x² ∈ WE(λ²)`:
1. `∑_j (λ²_j - λ¹_j)(G_j(x²) - G_j(x¹)) ≤ 0` (the total externalities are a monotonically
   decreasing function of the price vector);
2. if `λ²` differs from `λ¹` only in the class `j`, with `λ¹_j < λ²_j`, then `G_j(x²) ≤ G_j(x¹)`
   (own-price monotonicity). -/
theorem lemma_4_1_multi (N : Inst) {J : Type} [Fintype J] [DecidableEq J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : J → N.Path → ℝ)
    (l₁ l₂ : J → ℝ) (hl₁ : ∀ j, 0 ≤ l₁ j) (hl₂ : ∀ j, 0 ≤ l₂ j) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) l₂) :
    ∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
        Inst.totalExt (Inst.constExt g0) j x₁) ≤ 0 ∧
      ∀ j, (∀ k, k ≠ j → l₁ k = l₂ k) → l₁ j < l₂ j →
        Inst.totalExt (Inst.constExt g0) j x₂ ≤ Inst.totalExt (Inst.constExt g0) j x₁ := by sorry

end CarbonPricingTraffic
