-- Prove2me | Theorems.hex_f8.hex_97.Thm_CarbonPricingTraffic_bpr_potential
-- name    : CarbonPricingTraffic.bpr_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:00.818475+00:00
-- url     : https://prove2.me/theorems/f897a5df-7d06-5f3b-ac8f-954b2d0e7255
-- title:
--   BPR travel times (15): monotone, with convex BMW potential $\alpha(x+\beta x^5/(5\gamma^4))$
-- statement:
--   The computational study instantiates the travel times with the BPR (Bureau of Public Roads) function (15),
--   $$
--   \tau(x)=\alpha\Bigl(1+\beta\Bigl(\frac x\gamma\Bigr)^4\Bigr),
--   $$
--   with free-flow travel time $\alpha\ge0$, congestion factor $\beta\ge0$ and capacity $\gamma>0$. Then:
--
--   1. $\tau$ is nondecreasing on $[0,\infty)$;
--   2. its Beckmann–McGuire–Winsten potential is
--   $$
--   \int_0^x\tau(t)\,dt=\alpha\Bigl(x+\frac{\beta\,x^5}{5\gamma^4}\Bigr)\qquad(x\in\mathbb R);
--   $$
--   3. this potential is convex on $[0,\infty)$.
--
--   Consequently, for a network whose edges carry BPR travel times, the BMW potential $\Phi(x)=\sum_e\int_0^{x_e}\tau_e$ is a convex function of the edge loads. This is why the study can compute Wardrop equilibria for $c^\lambda$ by minimizing the potential with a Frank–Wolfe method (Proposition 4.1).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, eq. (15), p. 35 ('This means we can minimize the BMW potential')

import Mathlib

namespace CarbonPricingTraffic

/-- **The BPR function (15)** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, p. 35). For `τ(x) = α (1 + β (x/γ)^4)` with `α, β ≥ 0` and `γ > 0`:
`τ` is monotone on `[0, ∞)`; its Beckmann–McGuire–Winsten potential is
`∫₀^x τ(t) dt = α (x + β x^5 / (5 γ^4))`; and this potential is convex on `[0, ∞)`, so the
BMW potential of a network with BPR travel times can be minimized by convex optimization. -/
theorem bpr_potential (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    MonotoneOn (fun x : ℝ => α * (1 + β * (x / γ) ^ 4)) (Set.Ici 0) ∧
    (∀ x : ℝ, ∫ t in (0 : ℝ)..x, α * (1 + β * (t / γ) ^ 4) = α * (x + β * x ^ 5 / (5 * γ ^ 4))) ∧
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => α * (x + β * x ^ 5 / (5 * γ ^ 4))) := by sorry

end CarbonPricingTraffic
