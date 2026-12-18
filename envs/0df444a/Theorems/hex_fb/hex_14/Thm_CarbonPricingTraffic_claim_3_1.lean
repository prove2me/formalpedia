-- Prove2me | Theorems.hex_fb.hex_14.Thm_CarbonPricingTraffic_claim_3_1
-- name    : CarbonPricingTraffic.claim_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:14.452245+00:00
-- url     : https://prove2.me/theorems/fb14fa96-01cd-5c55-a519-b1b8e3726e98
-- title:
--   Claim 3.1: implementable flows are the fixed points of $\Gamma$
-- statement:
--   Consider the routing model of Section 2 with a finite set $J$ of externality classes. The externality factors $g_{i,p,j}\ge0$ are constant, and $\tau$ is an arbitrary travel-time function. Let $B$ be a **Pareto-minimal** budget vector, and let
--   $$
--   F^*=\{x\in F : G_j(x)\le B_j\ \text{for all } j\in J\}
--   $$
--   be the set of feasible flows respecting $B$. Define the set-valued map $\Gamma:F^*\rightrightarrows F^*$ by
--   $$
--   \Gamma(u)=\operatorname*{arg\,min}_{x\in F^*}\ \sum_{(i,p)\in P}\tau_{i,p}(u)\,x_{i,p}.
--   $$
--
--   **Claim 3.1.** A feasible flow $u$ respecting $B$ is implementable (a Wardrop equilibrium for $c^\lambda$ for some $\lambda\in\mathbb R^J_{\ge0}$) if and only if $u$ is a fixed point of $\Gamma$, i.e. $u\in\Gamma(u)$.
--
--   The claim reduces implementability of Pareto-minimal budgets to a fixed-point problem. Kakutani's theorem then gives a fixed point, which proves Theorem 3.2.
--
--   **Formalization Note.** Constant externalities are `Inst.constExt g0`. The fixed-point condition $u\in\Gamma(u)$ is written out as membership in the set of minimizers of $x\mapsto\sum\tau_{i,p}(u)x_{i,p}$ over $F^*$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Claim 3.1 in the proof of Theorem 3.2, pp. 11-12

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Claim 3.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Claim 3.1 in the proof of Theorem 3.2, pp. 11-12). Constant externalities
`g_{i,p,j} ≥ 0`, a Pareto-minimal budget vector `B`, and `F* = {x ∈ F | x respects B}`. With
`Γ(u) = argmin_{x ∈ F*} ∑ τ_{i,p}(u) x_{i,p}`, a feasible flow `u` respecting `B` is implementable
if and only if `u` is a fixed point of `Γ`, i.e. `u ∈ Γ(u)`. -/
theorem claim_3_1 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) (B : J → ℝ)
    (hB : N.ParetoMinimal (Inst.constExt g0) B) (u : N.Flow) (hu : u ∈ N.feasible)
    (huB : N.Respects (Inst.constExt g0) B u) :
    N.FlowImplementable τ (Inst.constExt g0) u ↔
      u ∈ {x | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x ∧
        ∀ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y →
          ∑ ip, τ u ip * x ip ≤ ∑ ip, τ u ip * y ip} := by sorry

end CarbonPricingTraffic
