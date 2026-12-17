-- Prove2me | Theorems.hex_f1.hex_ed.Thm_CarbonPricingTraffic_proposition_4_2
-- name    : CarbonPricingTraffic.proposition_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:18.138618+00:00
-- url     : https://prove2.me/theorems/f1edc412-e5c1-525f-a5e1-01f7682936d3
-- title:
--   Proposition 4.2 — convex nonnegative (κ+1)-homogeneous potentials ⇔ κ-homogeneous maps with symmetric PSD Jacobian
-- statement:
--   Let $g:\mathbb R^P_{\ge0}\to\mathbb R^P$ be differentiable and $\kappa\ge0$. Then $g$ has a convex nonnegative potential $\Psi$ ($\nabla\Psi=g$ on $\mathbb R^P_{\ge0}$) that is positively homogeneous of degree $\kappa+1$ if and only if $g$ is positively homogeneous of degree $\kappa$, its Jacobian $Jg(x)$ is symmetric and positive semidefinite at every $x\in\mathbb R^P_{\ge0}$, and, if $\kappa=0$, $g$ is nonnegative.
--
--   Differences from the source:
--   - encoding: P (the commodity–path pairs) → any finite type ι; reason: the proposition is about maps on ℝ^P_{≥0} only; every finite P is such a type
--   - encoding: differentiability, gradient and Jacobian on ℝ^P_{≥0} → DifferentiableOn / fderivWithin on Set.Ici 0 at every point of the orthant; symmetric: ∂g_b/∂x_a = ∂g_a/∂x_b; PSD: ⟨v, Jg(x)v⟩ ≥ 0 for all v ∈ ℝ^ι; reason: within-derivatives are unique on the closed orthant (convex, nonempty interior); same instances
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Proposition 4.2, p. 21

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Proposition 4.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Proposition 4.2, p. 21). Let `g : ℝ^P_{≥0} → ℝ^P` be differentiable
and `κ ≥ 0`. Then `g` has a convex nonnegative potential which is positively homogeneous of degree
`κ + 1` iff `g` is positively homogeneous of degree `κ`, the Jacobian `Jg(x)` is symmetric and
positive semidefinite at every `x ∈ ℝ^P_{≥0}` and, if `κ = 0`, `g` is nonnegative.

**Formalization Note.** `P` is any finite index type `ι`. Differentiability, potentials and the
Jacobian are taken within the closed orthant `ℝ^ι_{≥0} = Set.Ici 0` at every one of its points
(`fderivWithin`, unique there). The potential `Ψ` has gradient `g(x)` at every `x ≥ 0` (the domain
of `g`). Symmetry: `∂g_b/∂x_a = ∂g_a/∂x_b`; positive semidefiniteness: `⟨v, Jg(x) v⟩ ≥ 0` for every
`v ∈ ℝ^ι`. Homogeneity uses the real power `a^κ`, `a > 0`. -/
theorem proposition_4_2 {ι : Type} [Fintype ι] [DecidableEq ι] (g : (ι → ℝ) → ι → ℝ)
    (hg : DifferentiableOn ℝ g (Set.Ici 0)) (κ : ℝ) (hκ : 0 ≤ κ) :
    (∃ Ψ : (ι → ℝ) → ℝ, HasPotentialOn (Set.Ici 0) Ψ g ∧ ConvexOn ℝ (Set.Ici 0) Ψ ∧
        (∀ x ∈ Set.Ici (0 : ι → ℝ), 0 ≤ Ψ x) ∧ PosHomogeneous Ψ (κ + 1)) ↔
      (PosHomogeneous g κ ∧
        (∀ x ∈ Set.Ici (0 : ι → ℝ), ∀ a b : ι,
          fderivWithin ℝ g (Set.Ici 0) x (Pi.single a 1) b =
            fderivWithin ℝ g (Set.Ici 0) x (Pi.single b 1) a) ∧
        (∀ x ∈ Set.Ici (0 : ι → ℝ), ∀ v : ι → ℝ,
          0 ≤ ∑ a, v a * fderivWithin ℝ g (Set.Ici 0) x v a) ∧
        (κ = 0 → ∀ x ∈ Set.Ici (0 : ι → ℝ), ∀ a, 0 ≤ g x a)) := by sorry

end CarbonPricingTraffic
