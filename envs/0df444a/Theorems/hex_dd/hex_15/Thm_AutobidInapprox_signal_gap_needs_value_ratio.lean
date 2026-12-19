-- Prove2me | Theorems.hex_dd.hex_15.Thm_AutobidInapprox_signal_gap_needs_value_ratio
-- name    : AutobidInapprox.signal_gap_needs_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:33:20.182679+00:00
-- url     : https://prove2.me/theorems/dd1508b7-5208-5cae-a407-14bfc87f24c6
-- title:
--   Under $\gamma$-signals, a gap beyond $2/(1+\gamma)$ needs values differing by a factor $1/\gamma$
-- statement:
--   Let $I$ be an instance with nonnegative values whose reserve prices are $\gamma$-approximate signals with $0<\gamma<1$ (Definition 3.16). Let $(m,x)$ be an autobidding equilibrium in which every item is fully allocated, and suppose
--
--   $$
--   2\,\mathrm{LWel}(x)\;<\;(1+\gamma)\,\sup_{x^*}\mathrm{LWel}(x^*),
--   $$
--
--   that is, the equilibrium is strictly worse than a $2/(1+\gamma)$-approximation. Then some item $j$ has autobidders $i,i'$ with
--
--   $$
--   0\;<\;v_{ij}\;<\;\gamma\,v_{i'j}.
--   $$
--
--   Theorem 3.19 shows that, under signals, approximating the optimal equilibrium within $2/(1+\gamma+\varepsilon)$ is NP-hard. This statement shows that equilibria strictly worse than $2/(1+\gamma)$ can only exist on instances with an item whose values differ by more than a factor $1/\gamma$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 3.16 (p. 17), Theorem 3.19 and the PoA discussion of Section 3.4 (p. 18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Under γ-signal reserves, a welfare gap beyond `2/(1 + γ)` needs values differing by a factor
`1/γ`** (Definition 3.16, arXiv:2602.09110v1, p. 17, and the threshold `2/(1 + γ + ε)` of
Theorem 3.19, p. 18). At an autobidding equilibrium with γ-approximate signals as reserve prices
(`0 < γ < 1`), nonnegative values and every item fully allocated, if
`2 · LWel(x) < (1 + γ) · sup LWel(x*)`, then some item `j` has autobidders `i, i'` with
`0 < v_{ij} < γ · v_{i'j}`. -/
theorem signal_gap_needs_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1)
    (hgap : 2 * I.welfare x < (1 + γ) * I.optAllocWelfare) :
    ∃ i i' j, 0 < I.val i j ∧ I.val i j < γ * I.val i' j := by
  sorry

end AutobidInapprox
