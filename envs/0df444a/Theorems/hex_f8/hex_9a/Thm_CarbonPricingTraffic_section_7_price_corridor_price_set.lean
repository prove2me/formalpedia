-- Prove2me | Theorems.hex_f8.hex_9a.Thm_CarbonPricingTraffic_section_7_price_corridor_price_set
-- name    : CarbonPricingTraffic.section_7_price_corridor_price_set
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:37:54.433361+00:00
-- url     : https://prove2.me/theorems/f89af7d2-12a0-5070-a0d3-e82bcf24f6a1
-- title:
--   The corridor-equilibrium prices form the clamped threshold interval
-- statement:
--   This result determines exactly which prices are corridor-equilibrium prices in a single-pollutant credit market with a price floor and ceiling. They form the interval obtained by clamping the two market thresholds into the corridor.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). Consider a single pollutant with constant per-unit emission factors $g\in\mathbb R^P$ and total emissions $G(z)=\sum_pg_pz_p$. For every price $t\ge0$, let $x(t)\in\mathrm{WE}(\tau+tg)$ be a Wardrop equilibrium; by strong monotonicity, $G(x(t))$ does not depend on the choice.
--
--   Let $B$ be a budget. Define two threshold prices:
--
--   - $m$ is the least $t\ge0$ such that every equilibrium at price $t$ meets the budget;
--   - $M$ is the least upper bound of $\{t\ge0:\ G(y)\ge B\text{ for some }y\in\mathrm{WE}(\tau+tg)\}\cup\{0\}$.
--
--   Let $\ell\ge0$ and $h$ be corridor bounds, and let $t\in[\ell,h]$. Then the following are equivalent:
--
--   1. $t$ is a corridor-equilibrium price: $G(x(t))\ge B$ if $t>\ell$, and $G(x(t))\le B$ if $t<h$.
--   2. $\min\{h,\max\{\ell,m\}\}\ \le\ t\ \le\ \min\{h,\max\{\ell,M\}\}$.
--
--   So the corridor-equilibrium prices form a closed interval. Its endpoints are the clamped minimal market price and the clamped threshold price $M$. This sharpens the result that the [clamped minimal price is a corridor price](p2m:theorem/d730f189-a616-590f-9dff-c240e5ec3a70), and identifies the possible limits of trial-and-error pricing in the corridor.
--
--   **Formalization Note.** The thresholds are given by `IsLeast` and `IsLUB`. The Wardrop sets are `N.WE1 τ g t` and emissions are `N.G1 g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1, p. 25 (strong monotonicity and the total externality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Single pollutant: a price `t ∈ [lo, hi]` is a corridor-equilibrium price iff `min hi (max lo m) ≤ t ≤ min hi (max lo Mx)`; the corridor prices form the clamped threshold interval. -/
theorem section_7_price_corridor_price_set (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B : ℝ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (t : ℝ) (ht : lo ≤ t ∧ t ≤ hi) :
    ((lo < t → B ≤ N.G1 g (xs t)) ∧ (t < hi → N.G1 g (xs t) ≤ B)) ↔
      (min hi (max lo m) ≤ t ∧ t ≤ min hi (max lo Mx)) := by sorry

end CarbonPricingTraffic
