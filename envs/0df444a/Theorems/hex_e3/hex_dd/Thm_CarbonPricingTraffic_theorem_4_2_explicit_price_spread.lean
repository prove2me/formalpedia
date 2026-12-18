-- Prove2me | Theorems.hex_e3.hex_dd.Thm_CarbonPricingTraffic_theorem_4_2_explicit_price_spread
-- name    : CarbonPricingTraffic.theorem_4_2_explicit_price_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:27:47.365845+00:00
-- url     : https://prove2.me/theorems/e3ddaeb7-ee7b-5b31-bd32-bcc1b8f564be
-- title:
--   Explicit strictly implementing price from travel-time spreads (monotone travel times)
-- statement:
--   Let the travel times $\tau$ be continuous and monotone on the set $F$ of feasible flows, and consider a single externality class with constant factors $g^0_{i,p}$, so $G(x)=\sum_{i,p}g^0_{i,p}x_{i,p}$. Let $B\in\mathbb R$ and let $z\in F$ be a feasible flow with $G(z)<B$. Define the **travel-time spread** of $z$,
--   $$C(z)=\sum_{i\in I}d_i\Bigl(\max_{p\in P_i}\tau_{i,p}(z)-\min_{p\in P_i}\tau_{i,p}(z)\Bigr).$$
--   Then every price $t>0$ with
--   $$t\,\bigl(B-G(z)\bigr)>C(z)$$
--   strictly implements $B$: the set $\mathrm{WE}(t)$ is nonempty, and every Wardrop equilibrium $x\in\mathrm{WE}(t)$ satisfies $G(x)<B$.
--
--   Section 4.2 gives explicit prices for strict implementability under smoothness assumptions and convex potentials, and Corollary 3.1 gives an explicit threshold for the minimal feasible budget. This result gives an explicit price for every strictly feasible budget under monotone travel times. The price is the travel-time spread of any budget-respecting flow $z$ divided by the slack $B-G(z)$ that $z$ leaves.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.2 (strict implementability with explicit prices, p. 24) and Corollary 3.1 (explicit threshold, p. 13); for monotone travel times and strictly feasible budgets

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **An explicit strictly implementing price from travel-time spreads** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.2, p. 24,
"strict implementability ... with explicit prices", and Corollary 3.1, p. 13, whose threshold is a
ratio of travel-time spreads to externality gaps; here for monotone travel times and any strictly
feasible budget). Let `τ` be continuous and monotone on `F` and let a single externality class
have constant factors `g0`. Let `z ∈ F` with `G(z) < B` and let
`C(z) = ∑_i d_i (max_p τ_{i,p}(z) − min_p τ_{i,p}(z))`. Then every price `t > 0` with
`t (B − G(z)) > C(z)` strictly implements `B`: `WE(t)` is nonempty and every `x ∈ WE(t)` has
`G(x) < B`. -/
theorem theorem_4_2_explicit_price_spread (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (B : ℝ) (z : N.Flow) (hz : z ∈ N.feasible) (hzB : N.G1 g0 z < B)
    (t : ℝ) (ht : 0 < t)
    (hbig : ∑ i, N.d i * (Finset.univ.sup' Finset.univ_nonempty (fun p : N.P i => τ z ⟨i, p⟩) -
        Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ z ⟨i, p⟩)) <
      t * (B - N.G1 g0 z)) :
    (N.WE1 τ g0 t).Nonempty ∧ ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x < B := by sorry

end CarbonPricingTraffic
