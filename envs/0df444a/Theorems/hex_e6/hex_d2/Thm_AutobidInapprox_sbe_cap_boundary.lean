-- Prove2me | Theorems.hex_e6.hex_d2.Thm_AutobidInapprox_sbe_cap_boundary
-- name    : AutobidInapprox.sbe_cap_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:25:29.605136+00:00
-- url     : https://prove2.me/theorems/e6d2288e-efe2-5bf5-90a3-af2475aaeb81
-- title:
--   Price-of-anarchy instance at the boundary cap $M\varepsilon=1$: equilibrium welfares fill $[1+\varepsilon,2]$
-- statement:
--   Fix $0<\varepsilon\le1$. Consider two autobidders and two items with values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, no reserve prices, and the boundary cap $M=1/\varepsilon$, so that $M\varepsilon=1$.
--
--   1. Every autobidding equilibrium $(m,x)$ (Definition 2.1) satisfies
--   $$
--   1+\varepsilon\le\mathrm{Wel}(x)\le2 .
--   $$
--   2. For every $t\in[0,1]$, the multipliers $m=(1/\varepsilon,\,1)$ together with the allocation
--   $$
--   x=\begin{pmatrix}1 & t\\ 0 & 1-t\end{pmatrix}
--   $$
--   form an autobidding equilibrium with welfare $1+t\varepsilon+(1-t)$. Here item $0$ goes to autobidder $0$, and item $1$ is split, with fraction $t$ to autobidder $0$ and fraction $1-t$ to autobidder $1$.
--
--   Consequently, the set of equilibrium welfares at the boundary cap is the whole interval $[1+\varepsilon,2]$. This completes the cap dichotomy for this instance: for $M\varepsilon<1$ every equilibrium is optimal, for $M\varepsilon>1$ every equilibrium has welfare $1+\varepsilon$, and at $M\varepsilon=1$ both autobidders bid $1$ on item $1$, so any split of the tie is an equilibrium.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The boundary case `M ε = 1` of the price-of-anarchy instance** (Definition 2.1 and
Proposition 2.6, arXiv:2602.09110v1, pp. 7-9). For `0 < ε ≤ 1` consider two autobidders and two
items with values `(1, ε)` and `(0, 1)`, cap `M = 1/ε` and no reserve prices.
1. Every autobidding equilibrium has welfare in `[1 + ε, 2]`.
2. For every `t ∈ [0, 1]`, the multipliers `(1/ε, 1)` with item `0` given to autobidder `0` and
   item `1` split as `(t, 1 − t)` form an autobidding equilibrium of welfare `1 + t ε + (1 − t)`;
   so every welfare value in `[1 + ε, 2]` is attained. -/
theorem sbe_cap_boundary (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 1 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    (∀ m x, I.IsEquilibrium m x → 1 + ε ≤ I.welfare x ∧ I.welfare x ≤ 2) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      I.IsEquilibrium ![1 / ε, 1] ![![1, t], ![0, 1 - t]] ∧
      I.welfare ![![1, t], ![0, 1 - t]] = 1 + t * ε + (1 - t)) := by
  sorry

end AutobidInapprox
