-- Prove2me | Theorems.hex_ed.hex_1c.Thm_CarbonPricingTraffic_section_5_3_market_prices_interval_monotone
-- name    : CarbonPricingTraffic.section_5_3_market_prices_interval_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:26:03.845843+00:00
-- url     : https://prove2.me/theorems/ed1c585c-1548-594a-af26-18fd88b2d611
-- title:
--   Market equilibrium prices form a closed interval for monotone travel times
-- statement:
--   Let $(B,g)$ be a feasible tradable credit scheme with nonnegative constant charges $g_{i,p}\ge0$, so that some feasible flow has $G(x)=\sum_{(i,p)}g_{i,p}x_{i,p}\le B$. A price $t\ge0$ is a **market equilibrium price** if some $x\in\mathrm{WE}(t)$ satisfies $G(x)\le B$ and $t\,(G(x)-B)=0$. Assume the travel times $\tau$ are continuous and **monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle\ge0\qquad(x,y\in F),$$
--   which allows asymmetric travel times without a potential. Then:
--
--   1. the set of market equilibrium prices is nonempty, closed and convex, so it is a closed interval in $\mathbb R_{\ge0}$;
--   2. if $t_1<t<t_2$, where $t_1,t_2$ are market equilibrium prices, then **every** $x\in\mathrm{WE}(t)$ satisfies $G(x)=B$; in particular $(x,t)$ is a market equilibrium.
--
--   Lemma 5.6 proves the interval structure for travel times with a convex potential. The only property of the potential used there is the monotonicity of total externality in the price (Lemma 4.1), and that monotonicity holds for all monotone travel times.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.6 and Claim 5.1, p. 34 (market equilibrium prices form the interval [λ_low, λ_high] for travel times with a convex potential), generalized to continuous monotone travel times; Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Market equilibrium prices form a closed interval for monotone travel times** (generalization
of Lemma 5.6, p. 34, of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, from travel times with a convex potential to continuous monotone
travel times). Let `(B, g0)` be a feasible tradable credit scheme with nonnegative constant charges
`g0`, and let `τ` be continuous and monotone on `F` (`⟨τ(x) − τ(y), x − y⟩ ≥ 0`). Then the set of
market equilibrium prices is nonempty, closed and convex (a closed interval of `ℝ_{≥0}`).
Moreover, if `t₁ < t < t₂` with `t₁, t₂` market equilibrium prices, then every `x ∈ WE(t)`
satisfies `G(x) = B`, so `(x, t)` is a market equilibrium. -/
theorem section_5_3_market_prices_interval_monotone (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) (B : ℝ) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t}.Nonempty ∧
      IsClosed {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} ∧
      Convex ℝ {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} ∧
      ∀ t₁ t t₂ : ℝ, N.IsMarketEqPrice τ g0 B t₁ → N.IsMarketEqPrice τ g0 B t₂ → t₁ < t → t < t₂ →
        ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x = B := by sorry

end CarbonPricingTraffic
