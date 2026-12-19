-- Prove2me | Theorems.hex_f0.hex_fd.Thm_CarbonPricingTraffic_section_7_price_corridor_budget_deviation
-- name    : CarbonPricingTraffic.section_7_price_corridor_budget_deviation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:13:43.922653+00:00
-- url     : https://prove2.me/theorems/f0fd0a52-0d76-552e-944a-cfd8ee9780ef
-- title:
--   How far a price corridor lets emissions deviate from the budget
-- statement:
--   A price ceiling protects drivers from high carbon prices but may let emissions exceed the budget, and a price floor may push emissions below it. This result bounds both deviations in terms of how far the minimal implementing price lies outside the corridor.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant per-unit emission factors with total emissions $G(z)=\sum_pg_pz_p$, and let $B$ be a budget. For every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$, and let $m$ be the minimal price implementing $B$. For a price corridor $0\le\ell\le h$, let $\lambda_c=\min(h,\max(\ell,m))$ be the corridor equilibrium price. Then every equilibrium $y\in\mathrm{WE}(\tau+\lambda_cg)$ satisfies:
--
--   1. (excess due to the ceiling)
--   $$G(y)-B\le\frac{\|g\|^2}{\mu}\,\max(0,\ m-h);$$
--   2. (shortfall due to the floor) if $m>0$,
--   $$B-G(y)\le\frac{\|g\|^2}{\mu}\,\max(0,\ \ell-m).$$
--
--   In particular, if $m>0$ lies inside the corridor, then $G(y)=B$. The deviation grows at most linearly with the distance of $m$ from the corridor.
--
--   **Formalization Note** The bounds are stated multiplied by $\mu$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1 and Remark 4.1, p. 25 (monotonicity of the total externality and minimal price); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **How far a price corridor lets emissions deviate from the budget** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and Remark 4.1,
p. 25, Lipschitz monotonicity of the total externality and the minimal price; Section 1, p. 3,
ETS-II). Let `τ` be `μ`-strongly monotone on the feasible set, `g` constant emission factors, `B` a
budget, `xs t ∈ WE(τ + t g)` for `t ≥ 0`, and `m` the minimal price implementing `B`. For a corridor
`0 ≤ lo ≤ hi`, let `λc = min(hi, max(lo, m))`. Then every equilibrium `y` at `λc` satisfies
`μ (G(y) − B) ≤ max(0, m − hi) ‖g‖²` (the excess caused by the ceiling), and if `m > 0` also
`μ (B − G(y)) ≤ max(0, lo − m) ‖g‖²` (the shortfall caused by the floor). -/
theorem section_7_price_corridor_budget_deviation (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B : ℝ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) :
    let lc := min hi (max lo m)
    (∀ y ∈ N.WE1 τ g lc, μ * (N.G1 g y - B) ≤ max 0 (m - hi) * ∑ ip, g ip ^ 2) ∧
      (0 < m → ∀ y ∈ N.WE1 τ g lc, μ * (B - N.G1 g y) ≤ max 0 (lo - m) * ∑ ip, g ip ^ 2) := by sorry

end CarbonPricingTraffic
