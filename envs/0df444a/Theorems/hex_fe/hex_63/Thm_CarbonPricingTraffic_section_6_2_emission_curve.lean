-- Prove2me | Theorems.hex_fe.hex_63.Thm_CarbonPricingTraffic_section_6_2_emission_curve
-- name    : CarbonPricingTraffic.section_6_2_emission_curve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:00:14.591779+00:00
-- url     : https://prove2.me/theorems/fe637924-28e8-58c0-8b7b-38e76c545694
-- title:
--   The emission and travel-time curves are well defined; the emission curve is nonincreasing
-- statement:
--   Consider a network with a finite edge set $E$. Edge $e$ has a **continuous, strictly increasing** travel-time function $t_e$ and a constant emission factor $g_e$. Paths have travel times $\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e)$ and emissions $g_{i,p}=\sum_{e\in p}g_e$, where $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$. Then there are functions $\Gamma,\Theta:\mathbb R\to\mathbb R$ such that:
--
--   1. $\Gamma$ is **nonincreasing** on $[0,\infty)$;
--   2. for every carbon price $\lambda\ge0$, Wardrop equilibria exist, and every equilibrium $x\in\mathrm{WE}(\lambda)$ has
--   $$G(x)=\sum_{e\in E}g_e\,x_e=\Gamma(\lambda)\qquad\text{and}\qquad\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}=\Theta(\lambda).$$
--
--   So the **emission curve** $\lambda\mapsto\Gamma(\lambda)$ and the **travel-time curve** $\lambda\mapsto\Theta(\lambda)$ plotted in the computational study (Figures 4 and 5) are well-defined functions of the price, independent of which equilibrium is selected. The emission curve is monotonically decreasing, as guaranteed by Lemma 4.1. This holds for any continuous strictly increasing separable travel times, in particular for the BPR functions (15) with positive coefficients.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, p. 36, Figures 4 and 5 (total emission and total travel time as functions of the price; monotone decrease guaranteed by Lemma 4.1)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The emission curve and the travel-time curve are well defined; the emission curve is
nonincreasing** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 6.2, p. 36, Figures 4 and 5: "the effect of the carbon price on the total
carbon emission, i.e., `G(x(λ)) = ∑_{e ∈ E} g_e · x(λ)_e`, and the total travel time ... The figure
demonstrates that the total emission is monotonically decreasing, as guaranteed by Lemma 4.1").
Let `E` be a finite set of edges, `uses (i,p) e` say that path `p` of commodity `i` uses `e`, every
edge a continuous strictly increasing travel time `t_e`, and `g_e` edge emission factors;
`τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)`, `g_{i,p} = ∑_{e ∈ p} g_e`. Then there are functions `Γ, Θ : ℝ → ℝ`
such that `Γ` is nonincreasing on `[0, ∞)`, and for every price `λ ≥ 0` equilibria exist and every
`x ∈ WE(λ)` has total emission `G(x) = Γ(λ)` and total travel time `⟨τ(x), x⟩ = Θ(λ)`. -/
theorem section_6_2_emission_curve (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hcont : ∀ e, Continuous (t e)) (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    ∃ Γ Θ : ℝ → ℝ, AntitoneOn Γ (Set.Ici 0) ∧
      ∀ l : ℝ, 0 ≤ l → (N.WE1 τ g0 l).Nonempty ∧
        ∀ x ∈ N.WE1 τ g0 l, N.G1 g0 x = Γ l ∧ ∑ ip, τ x ip * x ip = Θ l := by sorry

end CarbonPricingTraffic
