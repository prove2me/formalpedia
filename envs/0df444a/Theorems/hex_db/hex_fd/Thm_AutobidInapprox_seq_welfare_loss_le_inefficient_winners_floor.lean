-- Prove2me | Theorems.hex_db.hex_fd.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_floor
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_floor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:29:01.258303+00:00
-- url     : https://prove2.me/theorems/dbfd7a1e-d381-5ed6-b413-9cf38d7f5f45
-- title:
--   Sequences with multiplier floor $L$: $M(\mathrm{OPT}-\overline{\mathrm{Wel}}_T)\le(M-L)\sum_{i\in W}(\overline{\mathrm{Wel}}_{T,i}+\beta)$
-- statement:
--   This result is an inefficient-winner refinement of the welfare-loss bound for autobidding sequences whose multipliers never drop below a floor $L$. Responsive learning sequences (Definition 4.7, Item 2) have this property, with the safe multipliers $m_{\mathrm{safe},i}$ playing the role of the floor.
--
--   Consider an instance with multiplier cap $M$, a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$, and let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), and suppose that $m^{(t)}_i\ge L$ for all rounds $t\in\{1,\dots,T\}$ and all $i$. Call $i$ an **inefficient winner** if $x^{(t)}_{ij}>0$ for some round $t$ and some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   M\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\Bigr)\;\le\;(M-L)\sum_{i\in W}\Bigl(\frac1T\sum_{t=1}^T\sum_{j\in S}x^{(t)}_{ij}v_{ij}+\beta\Bigr).
--   $$
--
--   For $L=1$ this is the cap version. As the floor rises towards $M$, the bound forces the average welfare towards the optimum, up to the RoS slack.
--
--   **Formalization Note** The floor is a hypothesis `∀ t ∈ [1,T], ∀ i, L ≤ m t i`. No sign condition on $L$ is needed, since $L\le M$ follows from $L\le m^{(1)}_i\le M$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Definition 4.7 Item 2 (p. 21), with Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Inefficient-winner bound for sequences with a multiplier floor** (Definitions 4.1 and 4.7,
arXiv:2602.09110v1, pp. 18-21, with the accounting of Proposition 2.6, p. 9, and Section A.1,
p. 26). Let `(m^{(t)}, x^{(t)})_{t=1}^T` be a second-price sequence satisfying the `β`-approximate
time-average RoS constraints on an instance with nonnegative values and cap `M`, and suppose every
multiplier stays above a floor `L` (`m^{(t)}_i ≥ L`, as guaranteed by the safe multipliers of a
responsive learning sequence). Call `i` an *inefficient winner* if `x^{(t)}_{ij} > 0` for some round
`t ∈ [T]` and item `j` with `v_{ij} < max_{i'} v_{i'j}`. Then
`M (sup_{x*} Wel(x*) - (1/T) Σ_t Wel(x^{(t)}))` is at most `M - L` times the sum, over the
inefficient winners `i`, of `(1/T) Σ_t Σ_j x^{(t)}_{ij} v_{ij} + β`. -/
theorem seq_welfare_loss_le_inefficient_winners_floor {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (L : ℝ)
    (hL : ∀ t ∈ Finset.Icc 1 T, ∀ i, L ≤ m t i) :
    I.M * (I.optAllocWelfare - I.seqWelfare T x) ≤
      (I.M - L) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  sorry

end AutobidInapprox
