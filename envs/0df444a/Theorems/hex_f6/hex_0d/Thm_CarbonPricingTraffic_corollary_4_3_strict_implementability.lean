-- Prove2me | Theorems.hex_f6.hex_0d.Thm_CarbonPricingTraffic_corollary_4_3_strict_implementability
-- name    : CarbonPricingTraffic.corollary_4_3_strict_implementability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:39:49.759793+00:00
-- url     : https://prove2.me/theorems/f60d44d3-cbda-5709-8bcd-9449610ab909
-- title:
--   Every sufficiently large price strictly implements the budget $(d+1)B$
-- statement:
--   Consider a traffic network with a single externality class. Let the travel times $\tau$ have a convex potential $\Phi$ and the externality function $g$ have a convex potential $\Psi$ on the set $F$ of feasible flows. Suppose that for some $d\ge0$ every feasible flow satisfies
--   $$
--   \Psi(x)\le G(x)\le(d+1)\,\Psi(x),
--   $$
--   as in the proof of Corollary 4.3 for externalities $g=\sum_{\kappa}g^{[\kappa]}$ with nonnegative convex potentials homogeneous of degree $\kappa+1\le d+1$. Let $B\ge0$ and let $y\in F$ strictly respect $B$, i.e. $G(y)<B$. Then:
--
--   1. There is a threshold $\lambda_0\ge0$ such that for **every** price $\lambda\ge\lambda_0$ the set $\mathrm{WE}(\lambda)$ is nonempty and every $x\in\mathrm{WE}(\lambda)$ satisfies
--   $$
--   G(x)\le(d+1)\,B .
--   $$
--   2. In particular, the budget $(d+1)B$ is strictly implementable.
--
--   Corollary 4.3.2 obtains the relaxed budget $(d+1)B$ through a constrained convex program and a KKT multiplier, and guarantees one respecting equilibrium. Here every equilibrium respects it, at every sufficiently high price, under the sandwich condition alone. One may take $\lambda_0=\dfrac{\Phi(y)-\min_F\Phi}{B-G(y)}+1$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.3 statement 2 and its proof (pp. 23-24), Theorem 4.2 (p. 24), Lemma 4.1 exchange argument (p. 25)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Every sufficiently large price strictly implements the budget `(d + 1) B`** (companion to
Corollary 4.3.2, pp. 23–24, and Theorem 4.2, p. 24, of Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, for a single externality class, under the
sandwich hypothesis instead of smoothness). Assume `τ` has a convex potential `Φ`,
the externality function `g` has a convex potential `Ψ`, and for some `d ≥ 0` every feasible flow
satisfies `Ψ(x) ≤ G(x) ≤ (d + 1) Ψ(x)` (the sandwich of the proof of Corollary 4.3). Let `B ≥ 0` and let
`y` be a feasible flow strictly respecting `B`, `G(y) < B`. Then there is a threshold `λ₀ ≥ 0` such that
for every price `λ ≥ λ₀` the set `WE(λ)` is nonempty and every `x ∈ WE(λ)` satisfies
`G(x) ≤ (d + 1) B`. In particular the budget `(d + 1) B` is strictly implementable. -/
theorem corollary_4_3_strict_implementability (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (d : ℝ) (hd : 0 ≤ d)
    (hsand : ∀ x ∈ N.feasible, Ψ x ≤ Inst.totalExt (fun (_ : Unit) => g) () x ∧
      Inst.totalExt (fun (_ : Unit) => g) () x ≤ (d + 1) * Ψ x)
    (B : ℝ) (hB : 0 ≤ B) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : Inst.totalExt (fun (_ : Unit) => g) () y < B) :
    (∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t →
      (N.WE τ (fun (_ : Unit) => g) (fun _ => t)).Nonempty ∧
        ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
          Inst.totalExt (fun (_ : Unit) => g) () x ≤ (d + 1) * B) ∧
      N.StrictlyImplementable τ (fun (_ : Unit) => g) (fun _ => (d + 1) * B) := by sorry

end CarbonPricingTraffic
