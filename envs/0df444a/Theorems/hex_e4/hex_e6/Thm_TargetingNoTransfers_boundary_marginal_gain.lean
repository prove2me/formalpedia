-- Prove2me | Theorems.hex_e4.hex_e6.Thm_TargetingNoTransfers_boundary_marginal_gain
-- name    : TargetingNoTransfers.boundary_marginal_gain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:04:28.332135+00:00
-- url     : https://prove2.me/theorems/e4e6b428-ebff-561c-a159-f477e7d6360d
-- title:
--   Unbounded marginal gain at a nonzero boundary supply
-- statement:
--   Fix a nonnegative, nonzero supply allocation for a group and a good $j$ of which it receives zero. The attainable incremental welfare per unit of that good is unbounded:
--   $$\forall L\in\mathbb R\quad\exists t>0:\quad W_r(s+te_j)>W_r(s)+Lt.$$
--   This is the unbounded-slope consequence of Lemma 11 used in the optimal split argument.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix E.1, pp. 61–62, Lemma 11 and its sequence of cutoff options

import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups
open MeasureTheory TargetingNoTransfers

theorem TargetingNoTransfers.boundary_marginal_gain {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (r : Fin R)
    (s : Pt N) (hs : ∀ i, 0 ≤ s i) (j k : Fin N) (hj : s j = 0) (hk : 0 < s k) :
    ∀ L : ℝ, ∃ t : ℝ, 0 < t ∧ groupValue GP r s + L * t < groupValue GP r (s + t • basisVec j) := by sorry
