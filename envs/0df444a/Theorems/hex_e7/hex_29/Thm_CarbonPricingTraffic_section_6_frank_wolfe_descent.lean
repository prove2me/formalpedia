-- Prove2me | Theorems.hex_e7.hex_29.Thm_CarbonPricingTraffic_section_6_frank_wolfe_descent
-- name    : CarbonPricingTraffic.section_6_frank_wolfe_descent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:34:59.489516+00:00
-- url     : https://prove2.me/theorems/e729c326-ab69-571b-b1b1-380f6c77f6a7
-- title:
--   Frank–Wolfe step: strict potential decrease away from equilibrium
-- statement:
--   Let $\Phi$ be a potential of the path cost $c$ on the set $F$ of feasible flows (Definition 4.1): $\Phi$ is differentiable on $\mathbb R^P_{\ge0}$ with $\nabla\Phi(x)=c(x)$ for every $x\in F$. Convexity is not assumed. Let $x\in F$ be a feasible flow that is **not** a Wardrop equilibrium for $c$. Then there is a feasible flow $y$ such that:
--
--   1. $y$ is an all-or-nothing flow on cheapest paths: $y_{i,p}>0$ implies $c_{i,p}(x)\le c_{i,q}(x)$ for all $q\in P_i$; this is the solution of the linearized Frank–Wolfe subproblem;
--   2. $y-x$ is a descent direction: $\langle c(x),y-x\rangle<0$;
--   3. there is $s_0\in(0,1]$ such that for every step size $s\in(0,s_0]$ the Frank–Wolfe iterate $x+s(y-x)$ is feasible and
--   $$\Phi\big(x+s(y-x)\big)<\Phi(x).$$
--
--   This is the basic progress guarantee of the Frank–Wolfe method that Section 6 uses to compute equilibria by minimizing the BMW potential $\Phi_\lambda$. Unless the current flow is already an equilibrium, one shortest-path computation per commodity produces a direction along which the potential strictly decreases.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35 (Frank–Wolfe minimization of the BMW potential with shortest-path subproblems); Definition 4.1, p. 18

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Frank–Wolfe descent step** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35: equilibria are computed by minimizing the
BMW potential with "a simple Frank–Wolfe type algorithm", whose linearized subproblems are
shortest-path problems). Let `Φ` be a potential of the cost `c` on `F` (Definition 4.1: `Φ` is
differentiable on `ℝ^P_{≥0}` with gradient `c(x)` at every `x ∈ F`; no convexity is needed), and let
`x ∈ F` not be a Wardrop equilibrium for `c`. Then there is an all-or-nothing flow `y ∈ F` that uses
only cheapest paths with respect to `c(x)` (the solution of the linearized subproblem), the
direction `y − x` has negative slope `⟨c(x), y − x⟩ < 0`, and there is `s₀ ∈ (0, 1]` such that for
every step size `s ∈ (0, s₀]` the Frank–Wolfe iterate `x + s (y − x)` is feasible and has strictly
smaller potential than `x`. -/
theorem section_6_frank_wolfe_descent (N : Inst) (c : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : HasPotentialOn N.feasible Φ c) (x : N.Flow) (hx : x ∈ N.feasible)
    (hnw : ¬ N.IsWardrop c x) :
    ∃ y ∈ N.feasible, (∀ ip : N.Path, 0 < y ip → ∀ q : N.P ip.1, c x ip ≤ c x ⟨ip.1, q⟩) ∧
      ∑ ip, c x ip * (y ip - x ip) < 0 ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
        x + s • (y - x) ∈ N.feasible ∧ Φ (x + s • (y - x)) < Φ x := by sorry

end CarbonPricingTraffic
