-- Prove2me | Theorems.hex_ff.hex_11.Thm_RecoveryStorage3SUM_Tradeoff_out_length_le_L
-- name    : RecoveryStorage3SUM.Tradeoff.out_length_le_L
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:14.450509+00:00
-- url     : https://prove2.me/theorems/ff11d120-ff3a-5645-afd9-fa4720b5a653
-- title:
--   Section 5.1: the capped output satisfies $|out|\le L$
-- statement:
--   The output of the capped expansion has at most $L$ pairs, from Section 5.1 ('Computing $z_j(c)$ from the output costs additional $O(|out|)=O(L)$ time'), p.14.
--
--   Let $\mathrm{reads}$ be the list of pairs $(a,b)$ that the expansion step of $\mathrm{Recover}(r)$ would read, in order. Let $L\in\mathbb N$ be the reading cap of Algorithm 2 (line 7), and let $P$ be the emission test ($a+b\notin C^\star$, line 8). The output $\mathrm{out}$ consists of the pairs among the first $L$ reads that pass $P$. Then
--
--   $$|\mathrm{out}|\le L\qquad\text{and}\qquad|\mathrm{out}|\le|\mathrm{reads}| .$$
--
--   Consequently the scans of $\mathrm{out}$ that compute $z_j(c)$ (Section 3.3) and $\widehat\Phi(c)$ (Section 5.3) each cost $O(L)$ time per target and run, as used in the time analysis.
--
--   **Formalization Note** The capped output is modelled as `(reads.take L).filter P`, as in the platform theorem `RecoveryStorage3SUM.Tradeoff.cap_output`.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.1 ('Computing z_j(c) from the output costs additional O(|out|) = O(L) time'), p.14; Algorithm 2 lines 7-8, p.9; Section 5.3 ('O(|out|) = O(L) time per target and run'), p.16

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1, p.14 ("Computing `z_j(c)` from the output costs additional `O(|out|) = O(L)`
time"): the output of the capped expansion keeps a sublist of the first `L` values read, so
`|out| ≤ L` (and `|out|` is at most the number of values available to read). -/
theorem out_length_le_L (reads : List (ℤ × ℤ)) (L : ℕ) (P : ℤ × ℤ → Bool) :
    ((reads.take L).filter P).length ≤ L ∧
      ((reads.take L).filter P).length ≤ reads.length := by sorry

end RecoveryStorage3SUM.Tradeoff
