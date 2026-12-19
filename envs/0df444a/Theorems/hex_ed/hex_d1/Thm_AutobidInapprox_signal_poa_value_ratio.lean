-- Prove2me | Theorems.hex_ed.hex_d1.Thm_AutobidInapprox_signal_poa_value_ratio
-- name    : AutobidInapprox.signal_poa_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:26:39.711018+00:00
-- url     : https://prove2.me/theorems/edd13ba4-0b07-5de1-aa10-6a6b3d12461d
-- title:
--   PoA under $\gamma$-signal reserves and per-item value ratio $\rho$
-- statement:
--   Let $I$ be an instance with nonnegative values whose reserve prices are $\gamma$-approximate signals with $0\le\gamma\le1$ (Definition 3.16). Suppose that on every item the values are within a factor $\rho\ge1$ of every positive value: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Then every autobidding equilibrium $(m,x)$ in which every item is fully allocated satisfies
--
--   $$
--   (\rho-\gamma)\,\sup_{x^*}\mathrm{LWel}(x^*)\;\le\;(2\rho-1-\gamma\rho)\,\mathrm{LWel}(x).
--   $$
--
--   As $\rho\to\infty$ this recovers the $2-\gamma$ bound of Balseiro et al. recalled in Section 3.4. For $\rho=1$, where all positive values on each item coincide, every such equilibrium is optimal. The bound holds whatever the multipliers are, so the hard instances behind Theorem 3.19 must contain items whose values differ by a large factor.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Definition 3.16 (p. 17) and the 2 − γ bound recalled in Section 3.4 (p. 18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Price of anarchy under γ-signal reserves and bounded per-item value ratio** (Definition 3.16,
arXiv:2602.09110v1, p. 17, and the `2 − γ` bound recalled in Section 3.4, p. 18). At an autobidding
equilibrium with γ-approximate signals as reserve prices (`0 ≤ γ ≤ 1`), nonnegative values and every
item fully allocated, on an instance whose values on every item are within a factor `ρ ≥ 1` of every
positive value (`v_{i'j} ≤ ρ · v_{ij}` whenever `v_{ij} > 0`),
`(ρ − γ) · sup LWel(x*) ≤ (2ρ − 1 − γρ) · LWel(x)`. -/
theorem signal_poa_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    (ρ - γ) * I.optAllocWelfare ≤ (2 * ρ - 1 - γ * ρ) * I.welfare x := by
  sorry

end AutobidInapprox
