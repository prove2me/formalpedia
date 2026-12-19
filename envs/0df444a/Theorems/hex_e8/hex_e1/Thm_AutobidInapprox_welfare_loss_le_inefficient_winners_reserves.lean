-- Prove2me | Theorems.hex_e8.hex_e1.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_reserves
-- name    : AutobidInapprox.welfare_loss_le_inefficient_winners_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:51:32.216965+00:00
-- url     : https://prove2.me/theorems/e8e10fdd-72b8-581e-b5f0-d63e8be9e04b
-- title:
--   With any reserve prices, welfare loss is at most the welfare of the inefficient winners
-- statement:
--   This result shows that the inefficient-winner refinement of Proposition 2.6 survives arbitrary reserve prices, including the reserve prices set to approximate signals of Definition 3.16, as long as every item is fully allocated.
--
--   Consider an instance with a finite nonempty set $N$ of autobidders, a finite set $S$ of items, nonnegative values $v_{ij}\ge0$, and arbitrary item reserves and signals. As in Remark 2.2 and footnote 9, the reserve faced by $i$ on $j$ is the larger of the two. Let $v^\star_j=\max_{i'}v_{i'j}$, and let $(m,x)$ be an autobidding equilibrium with $\sum_ix_{ij}=1$ for every item $j$. Call $i$ an **inefficient winner** if $x_{ij}>0$ for some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\;\le\;\sum_{i\in W}\sum_{j\in S}x_{ij}v_{ij}.
--   $$
--
--   In particular $\mathrm{OPT}\le2\,\mathrm{Wel}(x)$ for every fully allocated equilibrium, whatever the reserve prices. Reserves can only raise prices, and a higher price does not weaken the charging argument.
--
--   **Formalization Note** Full allocation is a hypothesis, since with positive reserves an item may stay partly unsold in equilibrium. The price is `max (effReserve i j) (highestOther m i j)`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 and Remark 2.2 (p. 8), Definition 3.16 with footnote 9 (p. 17), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Inefficient-winner bound with arbitrary reserve prices** (Remark 2.2 and Definition 2.1,
p. 8, Definition 3.16, p. 17, and the proof of Proposition 2.6 in Section A.1, p. 26, of
arXiv:2602.09110v1). Let `(m, x)` be an autobidding equilibrium of an instance with nonnegative
values and arbitrary reserve prices and signals, in which every item is fully allocated. Call `i` an
*inefficient winner* if `x_{ij} > 0` for some item `j` with `v_{ij} < max_{i'} v_{i'j}`. Then
`sup_{x*} Wel(x*) - Wel(x) ≤ Σ_{i inefficient winner} Σ_j x_{ij} v_{ij}`. -/
theorem welfare_loss_le_inefficient_winners_reserves {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
