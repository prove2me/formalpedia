-- Prove2me | Theorems.hex_e7.hex_b1.Thm_AutobidInapprox_signal_poa_spread_tight
-- name    : AutobidInapprox.signal_poa_spread_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:46:29.042489+00:00
-- url     : https://prove2.me/theorems/e7b15f09-b9c4-56a6-b214-ad5801f9f032
-- title:
--   The signal spread bound $(2\kappa-1-\gamma\kappa)/(\kappa-\gamma)$ is tight for every $\kappa\le M$
-- statement:
--   For all real numbers $1\le\kappa\le M$ and $0\le\gamma<1$, there is an instance with two autobidders and two items, multiplier cap $M$, no item reserve prices, and reserve prices set to $\gamma$-approximate signals (Definition 3.16). It has an autobidding equilibrium $(m,x)$ (Definition 2.1) in which every item is fully allocated and:
--
--   1. the multipliers have spread at most $\kappa$: $m_i\le\kappa\,m_{i'}$ for all $i,i'$;
--   2. the liquid welfare is $\mathrm{LWel}(x)=\kappa-\gamma$;
--   3. the optimal welfare is
--   $$
--   \sup_{x^*}\mathrm{LWel}(x^*)=2\kappa-1-\gamma\kappa .
--   $$
--
--   The instance has values $v_1=(1-\gamma,\;\kappa-1)$ and $v_2=(\kappa(1-\gamma),\;0)$, signals equal to $\gamma$ times the values, and multipliers $m=(\kappa,1)$. Autobidder 1 wins both items, and its return-on-spend constraint binds.
--
--   Every equilibrium of this kind, with spread at most $\kappa$, satisfies $(\kappa-\gamma)\mathrm{OPT}\le(2\kappa-1-\gamma\kappa)\mathrm{LWel}$. This example shows that bound is attained for every $\kappa\le M$. Since $(2\kappa-1-\gamma\kappa)/(\kappa-\gamma)$ increases to $2-\gamma$ as $\kappa\to\infty$, the worst case under signals is governed entirely by how far apart the multipliers are.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Definition 3.16 (p. 17) and the PoA discussion of Section 3.4 (p. 18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The signal spread bound `(2κ − 1 − γκ)/(κ − γ)` is tight for every spread and cap**
(Definition 3.16, arXiv:2602.09110v1, p. 17, and the PoA discussion of Section 3.4, p. 18, with the
multipliers of Definition 2.1, p. 8). For all `1 ≤ κ ≤ M` and `γ ∈ [0, 1)` there is an instance
with two autobidders and two items, multiplier cap `M`, no item reserve prices and γ-approximate
signals as reserve prices, having a fully allocated autobidding equilibrium with multiplier spread at
most `κ` and liquid welfare `κ − γ`, while the optimal welfare is `2κ − 1 − γκ`. -/
theorem signal_poa_spread_tight (M κ γ : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ i i', m i ≤ κ * m i') ∧ (∀ j, ∑ i, x i j = 1) ∧ I.welfare x = κ - γ ∧
      I.optAllocWelfare = 2 * κ - 1 - γ * κ := by
  sorry

end AutobidInapprox
