-- Prove2me | Theorems.hex_e3.hex_83.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_cap
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:16:12.369374+00:00
-- url     : https://prove2.me/theorems/e3833192-df11-5335-b0ff-898f5001e8b1
-- title:
--   Sequences: $M(\mathrm{OPT}-\overline{\mathrm{Wel}}_T)\le(M-1)\sum_{i\in W}(\overline{\mathrm{Wel}}_{T,i}+\beta)$
-- statement:
--   This is the sequence form, under Definition 4.1, of the cap-dependent inefficient-winner refinement of Proposition 2.6.
--
--   Consider an instance with multiplier cap $M$, a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$, and let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints. Call $i$ an **inefficient winner** if $x^{(t)}_{ij}>0$ for some round $t\in\{1,\dots,T\}$ and some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   M\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\Bigr)\;\le\;(M-1)\sum_{i\in W}\Bigl(\frac1T\sum_{t=1}^T\sum_{j\in S}x^{(t)}_{ij}v_{ij}+\beta\Bigr).
--   $$
--
--   Taking $W=N$ recovers the sequence price-of-anarchy bound with the factor $2-\tfrac1M$, up to the additive slack. The refinement charges the average welfare loss only to the autobidders that ever win a share inefficiently, at rate $1-\tfrac1M$.
--
--   **Formalization Note** The sequence is `IsSecondPriceSeq T β`. The top-bid condition and the bounds $1\le m^{(t)}_i\le M$ in every round come from Items 1–3 of Definition 4.1.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) with Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **For second-price sequences, `M` times the welfare loss is at most `M - 1` times the
inefficient winners' average welfare plus slack** (Definition 4.1, arXiv:2602.09110v1, pp. 18-19,
with the accounting of Proposition 2.6, p. 9, and Section A.1, p. 26). Let
`(m^{(t)}, x^{(t)})_{t=1}^T` be a second-price sequence satisfying the `β`-approximate time-average
RoS constraints on an instance with nonnegative values and cap `M`. Call `i` an *inefficient winner*
if `x^{(t)}_{ij} > 0` for some round `t ∈ [T]` and item `j` with `v_{ij} < max_{i'} v_{i'j}`. Then
`M (sup_{x*} Wel(x*) - (1/T) Σ_t Wel(x^{(t)}))` is at most `M - 1` times the sum, over the
inefficient winners `i`, of `(1/T) Σ_t Σ_j x^{(t)}_{ij} v_{ij} + β`. -/
theorem seq_welfare_loss_le_inefficient_winners_cap {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.M * (I.optAllocWelfare - I.seqWelfare T x) ≤
      (I.M - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  sorry

end AutobidInapprox
