-- Prove2me | Theorems.hex_e0.hex_d0.Thm_CarbonPricingTraffic_lemma_4_1_potential_limit
-- name    : CarbonPricingTraffic.lemma_4_1_potential_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:19:22.476484+00:00
-- url     : https://prove2.me/theorems/e0d01071-4c73-58cf-a5f2-b8bdf97aca25
-- title:
--   As the price grows, the equilibrium externality potential tends to its minimum over feasible flows
-- statement:
--   Consider a traffic network with a single externality class. Let the travel times $\tau$ have a convex potential $\Phi$ and the externality function $g$ (not necessarily constant) have a convex potential $\Psi$ on the compact set $F$ of feasible flows. Let $\lambda\mapsto x(\lambda)$ be any selection of Wardrop equilibria, $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda>0$. Then
--   $$
--   \lim_{\lambda\to\infty}\Psi\bigl(x(\lambda)\bigr)=\min_{y\in F}\Psi(y).
--   $$
--
--   For constant externality factors $\Psi$ is the total externality $G$, and $\min_F G=B_{\min}$ is the minimal feasible budget. Corollary 3.1 shows that, in that case, every equilibrium attains $B_{\min}$ once the price exceeds an explicit threshold, and the proof of Theorem 5.3 uses this to compute $B_{\min}$. The statement here is the asymptotic analogue for externalities with a convex potential: high prices drive the externality potential to its minimum, even though the minimum need not be attained at any finite price.
--
--   **Formalization Note** The minimum is written as $\inf\,\Psi(F)$, which is attained because $F$ is compact and nonempty and $\Psi$ is continuous on it.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.1 (p. 13) and proof of Theorem 5.3 (p. 35, computing B_min via a large price); asymptotic generalization to externalities with a convex potential, via Lemma 4.1's exchange argument (p. 25)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **High prices drive the externality potential to its minimum** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2; generalizes to non-constant
externalities the fact, used in Corollary 3.1, p. 13, and Section 5.3, p. 35, that for large prices
equilibria approach the minimal attainable total externality `B_min`). Assume `|J| = 1`, `τ` has a
convex potential `Φ` and the externality function `g` has a convex potential `Ψ`. For any selection
`λ ↦ x(λ) ∈ WE(λ)` of equilibria (`λ > 0`), `Ψ(x(λ)) → min_{y ∈ F} Ψ(y)` as `λ → ∞`. -/
theorem lemma_4_1_potential_limit (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (x : ℝ → N.Flow)
    (hx : ∀ t, 0 < t → x t ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t)) :
    Filter.Tendsto (fun t => Ψ (x t)) Filter.atTop (nhds (sInf (Ψ '' N.feasible))) := by sorry

end CarbonPricingTraffic
