-- Prove2me | Theorems.hex_fe.hex_a8.Thm_CarbonPricingTraffic_section_6_2_emission_curve_continuous
-- name    : CarbonPricingTraffic.section_6_2_emission_curve_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:03:13.215548+00:00
-- url     : https://prove2.me/theorems/fea8007c-93c9-5fed-8c84-230a5b23866a
-- title:
--   The emission and travel-time curves are continuous functions of the price
-- statement:
--   Consider a network with a finite edge set $E$. Edge $e$ has a **continuous, strictly increasing** travel-time function $t_e$ and a constant emission factor $g_e$. Paths have travel times $\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e)$ and emissions $g_{i,p}=\sum_{e\in p}g_e$, where $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$. Then there are **continuous** functions $\Gamma,\Theta:\mathbb R\to\mathbb R$ such that:
--
--   1. $\Gamma$ is nonincreasing on $[0,\infty)$;
--   2. for every price $\lambda$, Wardrop equilibria exist, and every $x\in\mathrm{WE}(\lambda)$ satisfies
--   $$G(x)=\Gamma(\lambda),\qquad\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}=\Theta(\lambda).$$
--
--   The total-emission and total-travel-time curves of the computational study (Figures 4 and 5) are therefore genuinely continuous curves for any continuous strictly increasing separable travel times, including the BPR functions with positive coefficients. They have no jumps, whichever equilibrium is computed. Theorem 5.1 gives the analogous statement, with piecewise affine curves, for piecewise affine travel times.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, p. 36, Figures 4 and 5; cf. Theorem 5.1, p. 27 (continuous equilibrium curve for piecewise affine travel times)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The emission curve and the travel-time curve are continuous** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, p. 36, Figures 4
and 5, which plot the total emission `G(x(λ))` and the total travel time as continuous curves of the
price; cf. Theorem 5.1, p. 27, for piecewise affine travel times). Let `E` be a finite set of edges,
`uses (i,p) e` say that path `p` of commodity `i` uses `e`, every edge a continuous strictly increasing
travel time `t_e`, and `g_e` edge emission factors; `τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)`,
`g_{i,p} = ∑_{e ∈ p} g_e`. Then there are continuous functions `Γ, Θ : ℝ → ℝ`, with `Γ`
nonincreasing on `[0, ∞)`, such that for every price `λ` equilibria exist and every `x ∈ WE(λ)` has
total emission `G(x) = Γ(λ)` and total travel time `⟨τ(x), x⟩ = Θ(λ)`. -/
theorem section_6_2_emission_curve_continuous (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hcont : ∀ e, Continuous (t e)) (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    ∃ Γ Θ : ℝ → ℝ, Continuous Γ ∧ Continuous Θ ∧ AntitoneOn Γ (Set.Ici 0) ∧
      ∀ l : ℝ, (N.WE1 τ g0 l).Nonempty ∧
        ∀ x ∈ N.WE1 τ g0 l, N.G1 g0 x = Γ l ∧ ∑ ip, τ x ip * x ip = Θ l := by sorry

end CarbonPricingTraffic
