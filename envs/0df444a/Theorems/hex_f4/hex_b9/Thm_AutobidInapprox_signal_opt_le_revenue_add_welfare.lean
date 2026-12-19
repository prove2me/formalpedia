-- Prove2me | Theorems.hex_f4.hex_b9.Thm_AutobidInapprox_signal_opt_le_revenue_add_welfare
-- name    : AutobidInapprox.signal_opt_le_revenue_add_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:04:12.289306+00:00
-- url     : https://prove2.me/theorems/f4b93ca6-73ed-59a4-95f3-86f22ea9b0ea
-- title:
--   Signals: $\mathrm{OPT}\le\mathrm{Rev}+(1-\gamma)\,\mathrm{Wel}$
-- statement:
--   This inequality interpolates between the revenue and welfare price-of-anarchy bounds under reserve prices set to approximate signals (Definition 3.16). Those bounds are due to Balseiro et al. (2021) and are recalled on pp. 17–18 of the source.
--
--   Consider an instance with nonnegative values $v_{ij}\ge0$ and signals $\gamma v_{ij}\le\mathrm{sig}_{ij}\le v_{ij}$ with $\gamma\le1$, used as reserve prices. Let $(m,x)$ be an autobidding equilibrium in which every item is fully allocated. Then
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)\;\le\;\mathrm{Rev}(m,x)+(1-\gamma)\,\mathrm{Wel}(x).
--   $$
--
--   Two known bounds follow at once:
--
--   1. since $\mathrm{Wel}(x)\le\mathrm{OPT}$, it gives $\gamma\cdot\mathrm{OPT}\le\mathrm{Rev}(m,x)$, the revenue bound $1/\gamma$;
--   2. since $\mathrm{Rev}(m,x)\le\mathrm{Wel}(x)$ by RoS, it gives $\mathrm{OPT}\le(2-\gamma)\,\mathrm{Wel}(x)$, the welfare bound $2-\gamma$.
--
--   The inequality is stronger than either bound alone. An equilibrium with low revenue must have high welfare, and conversely.
--
--   **Formalization Note** Full allocation is a hypothesis. The reserve faced by $i$ on $j$ is the maximum of the item reserve and $\mathrm{sig}_{ij}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 3.16 (p. 17) and the PoA bounds of Balseiro et al. recalled on pp. 17-18 (1/γ for revenue, 2-γ for welfare)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Optimal welfare is at most revenue plus `(1 - γ)` times welfare under approximate signals**
(Definition 3.16, p. 17, and the price-of-anarchy bounds of Balseiro et al. recalled on pp. 17-18 of
arXiv:2602.09110v1). Let the reserve prices be `γ`-approximate signals with `γ ≤ 1`, and let `(m, x)`
be an autobidding equilibrium of an instance with nonnegative values in which every item is fully
allocated. Then `sup_{x*} Wel(x*) ≤ Rev(m, x) + (1 - γ) Wel(x)`. This single inequality implies both
the revenue bound `γ · OPT ≤ Rev` (as `Wel ≤ OPT`) and the welfare bound `OPT ≤ (2 - γ) Wel`
(as `Rev ≤ Wel`). -/
theorem signal_opt_le_revenue_add_welfare {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare ≤ I.revenue m x + (1 - γ) * I.welfare x := by
  sorry
end AutobidInapprox
