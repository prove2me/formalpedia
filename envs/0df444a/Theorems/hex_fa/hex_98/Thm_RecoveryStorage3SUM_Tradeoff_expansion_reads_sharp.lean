-- Prove2me | Theorems.hex_fa.hex_98.Thm_RecoveryStorage3SUM_Tradeoff_expansion_reads_sharp
-- name    : RecoveryStorage3SUM.Tradeoff.expansion_reads_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:42.42912+00:00
-- url     : https://prove2.me/theorems/fa9872a4-3e4f-4c33-9cf6-98cc92ef5038
-- title:
--   Lemma 4.8 sharpness: the bound $|S|\le2|M_r|$ is attained
-- statement:
--   The counting bound in the proof of Lemma 4.8 (p.12) is sharp.
--
--   The proof of Lemma 4.8 uses two facts about the set $S$ of pairs read by the expansion in a clean run:
--
--   1. every read pair $(a,b)$ has $a\in\widehat A$, where $|\widehat A|\le|M_r|$ (Observation 4.5);
--   2. every read pair either belongs to $M_r$ or sums to the target $c$.
--
--   From these it concludes $|S|\le2|M_r|$. For every $k\in\mathbb N$ there are finite sets $S,M\subseteq\mathbb Z^2$, $\widehat A\subseteq\mathbb Z$ and an integer $c$ satisfying both facts (with $M$ in place of $M_r$) such that
--
--   $$|M|=k\qquad\text{and}\qquad |S|=2\,|M| .$$
--
--   Hence the factor $2$ in the bound $2|M_r|\le4n^\delta\log^2n\le L$ on the number of entries read cannot be improved from these two facts alone.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, Lemma 4.8 ('the expansion reads at most 2|M_r| ≤ 4n^δ log² n ≤ L values'), p.12; tightness of the counting argument

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Sharpness of the counting bound in Lemma 4.8 (p.12): for every `k` there are a read set `S`, a
set `M` (playing `M_r`) with `|M| = k`, a set `Â` with `|Â| ≤ |M|` and a target `c` such that every
read pair has its first coordinate in `Â` and is in `M` or sums to `c`, yet `|S| = 2 |M|`. So the
bound `|S| ≤ 2 |M_r|` from these hypotheses cannot be improved. -/
theorem expansion_reads_sharp (k : ℕ) :
    ∃ (S M : Finset (ℤ × ℤ)) (Ahat : Finset ℤ) (c : ℤ),
      (∀ x ∈ S, x.1 ∈ Ahat) ∧ (∀ x ∈ S, x ∈ M ∨ x.1 + x.2 = c) ∧ Ahat.card ≤ M.card ∧
        M.card = k ∧ S.card = 2 * M.card := by sorry

end RecoveryStorage3SUM.Tradeoff
