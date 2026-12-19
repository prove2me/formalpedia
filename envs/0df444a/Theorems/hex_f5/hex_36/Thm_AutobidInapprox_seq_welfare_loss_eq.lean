-- Prove2me | Theorems.hex_f5.hex_36.Thm_AutobidInapprox_seq_welfare_loss_eq
-- name    : AutobidInapprox.seq_welfare_loss_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:15:41.912593+00:00
-- url     : https://prove2.me/theorems/f536d4cb-11d5-5881-b2e9-c0530e0091a1
-- title:
--   Average welfare loss of a sequence equals averaged shortfall below top values
-- statement:
--   Let $I$ be an instance with at least one autobidder, and write $\bar v_j=\max_{i'}v_{i'j}$ for the top value of item $j$. Let $T\ge1$ and let $x^{(1)},\dots,x^{(T)}$ be allocations: in every round, $0\le x^{(t)}_{ij}\le1$ and every item is fully allocated. The average welfare of the sequence is $\overline{\mathrm{Wel}}=\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})$, as in Section 4.1. Then
--
--   $$
--   \sup_{x^*}\mathrm{Wel}(x^*)-\overline{\mathrm{Wel}}\;=\;\frac1T\sum_{t=1}^T\sum_j\sum_i x^{(t)}_{ij}\bigl(\bar v_j-v_{ij}\bigr).
--   $$
--
--   The average welfare loss of a sequence is exactly the time-averaged shortfall of the winners' values below the top values. This is the accounting identity underlying the welfare bounds for second-price sequences and responsive learning sequences in Section 4, applied round by round.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 and the welfare of a sequence (pp. 18-19), per-item accounting in the proof of Proposition 2.6 (Section A.1, p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Exact formula for the average welfare loss of a sequence** (the welfare of a sequence,
Definition 4.1 and p. 19 of arXiv:2602.09110v1, with the per-item accounting of Proposition 2.6,
Section A.1, p. 26). On any instance with at least one autobidder, if `T ≥ 1` and every round
`x^{(t)}` is an allocation, then
`sup_{x*} Wel(x*) − (1/T) Σ_t Wel(x^{(t)}) = (1/T) Σ_t Σ_j Σ_i x^{(t)}_{ij} (max_{i'} v_{i'j} − v_{ij})`. -/
theorem seq_welfare_loss_eq {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (T : ℕ) (hT : 1 ≤ T) (x : ℕ → N → S → ℝ)
    (hx : ∀ t ∈ Finset.Icc 1 T, IsAllocation (x t)) :
    I.optAllocWelfare - I.seqWelfare T x =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, ∑ i,
        x t i j * (Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) - I.val i j) := by
  sorry

end AutobidInapprox
