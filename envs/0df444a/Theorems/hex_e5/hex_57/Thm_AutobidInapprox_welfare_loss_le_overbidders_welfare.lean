-- Prove2me | Theorems.hex_e5.hex_57.Thm_AutobidInapprox_welfare_loss_le_overbidders_welfare
-- name    : AutobidInapprox.welfare_loss_le_overbidders_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:34:14.297228+00:00
-- url     : https://prove2.me/theorems/e557d83f-9a9b-594c-9a26-321bc162fb2e
-- title:
--   Welfare loss is at most the welfare of the overbidders ($m_i>1$)
-- statement:
--   This refinement of Proposition 2.6 shows that the welfare loss of an autobidding equilibrium can be charged entirely to the autobidders that bid above their values.
--
--   Consider an instance without reserve prices, with a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1). Then
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\;\le\;\sum_{i\in N:\;m_i>1}\ \sum_{j\in S}x_{ij}\,v_{ij}.
--   $$
--
--   That is, the welfare loss is at most the welfare accrued by the *overbidders*: autobidders whose multiplier exceeds $1$, so that they bid strictly more than their values. Two consequences:
--
--   1. Since every multiplier lies in $[1,M]$, this refines Proposition 2.6 ($\mathrm{OPT}\le2\,\mathrm{Wel}$).
--   2. Any equilibrium in which all multipliers equal $1$ is welfare-optimal, for every cap $M$. This generalizes the observation that cap $M=1$ forces optimality.
--
--   **Formalization Note** The set of overbidders is encoded by the indicator `if 1 < m i`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss is at most the welfare of the overbidders** (a refinement of Proposition 2.6,
arXiv:2602.09110v1, p. 9, following its proof in Section A.1, p. 26). In an autobidding equilibrium
`(m, x)` of a no-reserve instance with nonnegative values,
`sup_{x*} Wel(x*) - Wel(x) ≤ Σ_{i : m_i > 1} Σ_j x_{ij} v_{ij}`: only the autobidders that bid strictly
above their values can be charged for the welfare loss. In particular, an equilibrium in which every
multiplier equals `1` is welfare-optimal. -/
theorem welfare_loss_le_overbidders_welfare {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, (if 1 < m i then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
