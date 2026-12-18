-- Prove2me | Theorems.hex_e9.hex_4b.Thm_CarbonPricingTraffic_lemma_4_1_potential_low_price
-- name    : CarbonPricingTraffic.lemma_4_1_potential_low_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:21:51.287288+00:00
-- url     : https://prove2.me/theorems/e94b1e57-91c0-5da1-b420-4e8313c49ec7
-- title:
--   Small prices increase the travel-time potential by at most $O(\lambda)$
-- statement:
--   Consider a traffic network with a single externality class. Let the travel times $\tau$ have a convex potential $\Phi$ and the externality function $g$ have a convex potential $\Psi$ on the compact set $F$ of feasible flows (for constant externalities, $\Psi=G$).
--
--   1. There is a constant $C\ge0$ (for instance $C=\max_F\Psi-\min_F\Psi$) such that for every price $\lambda>0$ and every equilibrium $x\in\mathrm{WE}(\lambda)$,
--   $$
--   \Phi(x)\ \le\ \min_{y\in F}\Phi(y)+C\,\lambda .
--   $$
--   2. Consequently, for any selection $x(\lambda)\in\mathrm{WE}(\lambda)$,
--   $$
--   \lim_{\lambda\to0^+}\Phi\bigl(x(\lambda)\bigr)=\min_{y\in F}\Phi(y).
--   $$
--
--   The unpriced equilibria are exactly the minimizers of $\Phi$. Hence small prices move the travel-time potential away from its unpriced value by at most a linear amount. This complements the observation of Section 7 that total travel time increases only gradually with the price, and the [high-price limit](p2m:theorem/e0d01071-4c73-58cf-a5f2-b8bdf97aca25) of the externality potential.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (p. 39, total travel time increases gradually), proved via the exchange argument of Lemma 4.1 (p. 25) and Proposition 4.1 (p. 18)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Low prices cost little travel-time potential** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2; theoretical counterpart of the observation in
Section 7, p. 39, that total travel time increases only gradually with the price, proved with the
exchange argument of Lemma 4.1, p. 25). Assume `|J| = 1`, `τ` has a convex potential `Φ` and the
externality function `g` has a convex potential `Ψ`. Then there is a constant `C ≥ 0` (one may take
`C = max_F Ψ - min_F Ψ`) such that for every `λ > 0` and `x ∈ WE(λ)`:
`Φ(x) ≤ min_F Φ + C λ`. Consequently, for any selection `x(λ) ∈ WE(λ)`,
`Φ(x(λ)) → min_F Φ` as `λ → 0⁺`. -/
theorem lemma_4_1_potential_low_price (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
        Φ x ≤ sInf (Φ '' N.feasible) + C * t) ∧
      ∀ x : ℝ → N.Flow, (∀ t, 0 < t → x t ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t)) →
        Filter.Tendsto (fun t => Φ (x t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (sInf (Φ '' N.feasible))) := by sorry

end CarbonPricingTraffic
