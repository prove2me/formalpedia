-- Prove2me | Theorems.hex_fb.hex_5b.Thm_MindUpload_BinnedAuc_exactWinCountsFromTwoScoreBins
-- name    : MindUpload.BinnedAuc.exactWinCountsFromTwoScoreBins
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T09:28:46.245219+00:00
-- url     : https://prove2.me/theorems/fb5b632b-9f62-5583-9429-b657d7fadff0
-- title:
--   Exact AUROC numerator grid when only two score-bin label counts survive
-- statement:
--   In a binary-classification benchmark the original scores are known to be strictly ranked, but only a two-bin export remains. All scores in the high bin exceed all scores in the low bin. The export gives $p_L,n_L,p_H,n_H$, the positive and negative label counts in each bin. Nothing is known about the order of positive and negative items within a bin. Let $W$ count positive-negative pairs in which the positive item has the higher original score. When both labels occur, the original AUROC equals $W/((p_L+p_H)(n_L+n_H))$.
--
--   Prove the exact attainable integer grid:
--   $$
--   p_Hn_L \le W \le p_Hn_L+p_Ln_L+p_Hn_H.
--   $$
--   In particular, prove attainability of every integer in the interval. The formal model encodes a bin's ordering by listing, from highest-scoring to lowest-scoring positive item, the number of negative items it outranks. The resulting list is weakly decreasing and each entry is at most the bin's negative count. Conversely each such list represents an interleaving of positive and negative labels.
--
--   The public NeuroCore evaluation separates results for previously unseen participants. This auditing exercise asks what a coarse score export would preserve if a rank metric were additionally reported for such a group. It does not model pooling over participants, tied original scores, or statistical uncertainty.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

namespace MindUpload.BinnedAuc

theorem exactWinCountsFromTwoScoreBins
    (pL nL pH nH W : ℕ) :
    (∃ l h : List ℕ,
      l.length = pL ∧ h.length = pH ∧
      l.Pairwise (fun x y => y ≤ x) ∧ h.Pairwise (fun x y => y ≤ x) ∧
      (∀ x ∈ l, x ≤ nL) ∧ (∀ x ∈ h, x ≤ nH) ∧
      W = pH*nL+l.sum+h.sum) ↔
    pH*nL ≤ W ∧ W ≤ pH*nL+pL*nL+pH*nH := by sorry

end MindUpload.BinnedAuc
