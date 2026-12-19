-- Prove2me | Theorems.hex_fc.hex_ca.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_welfare
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:10:54.244204+00:00
-- url     : https://prove2.me/theorems/fcca4829-5eb6-5e41-9a8f-6e2538199a8a
-- title:
--   Sequences: welfare loss is at most the inefficient winners' average welfare plus slack
-- statement:
--   This is the sequence analogue, under Definition 4.1, of the inefficient-winner refinement of Proposition 2.6.
--
--   Let $N$ be a finite nonempty set of autobidders and $S$ a finite set of items, with nonnegative values $v_{ij}\ge0$, and let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints. Call $i$ an **inefficient winner** if $x^{(t)}_{ij}>0$ for some round $t\in\{1,\dots,T\}$ and some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)-\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\;\le\;\sum_{i\in W}\Bigl(\frac1T\sum_{t=1}^T\sum_{j\in S}x^{(t)}_{ij}v_{ij}+\beta\Bigr).
--   $$
--
--   The welfare lost by a learning dynamic is therefore charged only to the autobidders that ever win a share inefficiently: each pays for it with its average welfare plus the RoS slack $\beta$. The sequence form of Proposition 2.6 charges all $n$ autobidders and loses $n\beta$; here the additive loss is $|W|\beta$.
--
--   **Formalization Note** The sequence is `IsSecondPriceSeq T β`, whose RoS item compares average value with average highest-competing-bid payment minus $\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) with Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **For second-price sequences, welfare loss is at most the inefficient winners' average welfare
plus slack** (Definition 4.1, arXiv:2602.09110v1, pp. 18-19, with the accounting of
Proposition 2.6, p. 9, and Section A.1, p. 26). Let `(m^{(t)}, x^{(t)})_{t=1}^T` be a second-price
sequence satisfying the `β`-approximate time-average RoS constraints, on an instance with
nonnegative values. Call `i` an *inefficient winner* if `x^{(t)}_{ij} > 0` for some round
`t ∈ [T]` and item `j` with `v_{ij} < max_{i'} v_{i'j}`. Then
`sup_{x*} Wel(x*) - (1/T) Σ_t Wel(x^{(t)})` is at most the sum, over the inefficient winners `i`, of
`(1/T) Σ_t Σ_j x^{(t)}_{ij} v_{ij} + β`. -/
theorem seq_welfare_loss_le_inefficient_winners_welfare {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.optAllocWelfare - I.seqWelfare T x ≤
      ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  sorry

end AutobidInapprox
