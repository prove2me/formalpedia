-- Prove2me | Theorems.hex_f4.hex_2b.Thm_MetricTSPSublinear_cell_count_losses
-- name    : MetricTSPSublinear.cell_count_losses
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:33.195606+00:00
-- url     : https://prove2.me/theorems/f42bc1fc-bc13-5445-8853-03b0bd4a6141
-- title:
--   Lemma 8.8, Claim 8.15: per-cell losses $12r\cdot O(M/\ell+|S|)$ and $n^{1-a}\ell$ are $o(M)$
-- statement:
--   The parameter arithmetic behind two $o(M)$ estimates in Section 8 of Azarmehr–Behnezhad.
--
--   1. End of Section 8.1.2 (Lemma 8.8): "There are $O(M/\ell+|S|)$ interval cells, so the loss of $12r$ per cell is $o(M)$ in total."
--   2. Proof of Claim 8.15: the buffer cells have total core length $O(|S|\ell)=o(M)$, and "there are at most $n^{1-a}$ highly-populated interval cells, each of length at most $\ell$. Their total length is at most $n^{1-a}\cdot\ell=o(M)$."
--
--   **Setting.** Let $\widehat M$ be a real number and $a>0$. For $n>0$, let $r=\widehat M n^{-1+a/10}$ and $\ell=\widehat M n^{-1+a/2}$, as chosen in Section 5.2, and recall $|S|=\widetilde O(n^{1-a})$.
--
--   **Claim.**
--
--   1. For every real $n>0$,
--   $$12r\Bigl(\frac{\widehat M}{\ell}+n^{1-a}\Bigr)=12\widehat M\bigl(n^{-2a/5}+n^{-9a/10}\bigr),\qquad n^{1-a}\,\ell=\widehat M\,n^{-a/2}.$$
--   2. As $n\to\infty$ over the integers, both $12\widehat M(n^{-2a/5}+n^{-9a/10})$ and $\widehat M n^{-a/2}$ tend to $0$.
--
--   Since $\widehat M=\Theta(M)$, the total loss of $12r$ over $O(\widehat M/\ell+n^{1-a})$ cells and the total length $n^{1-a}\ell$ are both $o(M)$. Polylogarithmic factors hidden in $\widetilde O$ do not affect this, since each bound has a negative power of $n$.
--
--   **Formalization Note** The identity in item 1 for the cell count holds for every real $\widehat M$; when $\widehat M=0$ both sides vanish (division by zero is $0$ in Lean).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.2, last paragraph (p.29), and proof of Claim 8.15 (p.32)

import Mathlib

namespace MetricTSPSublinear

theorem cell_count_losses (Mhat a : ℝ) (ha : 0 < a) :
    (∀ n : ℝ, 0 < n →
      12 * (Mhat * n ^ (-1 + a / 10)) * (Mhat / (Mhat * n ^ (-1 + a / 2)) + n ^ (1 - a)) =
        12 * Mhat * (n ^ (-(2 * a / 5)) + n ^ (-(9 * a / 10))) ∧
      n ^ (1 - a) * (Mhat * n ^ (-1 + a / 2)) = Mhat * n ^ (-(a / 2))) ∧
    Filter.Tendsto (fun n : ℕ => 12 * Mhat * ((n : ℝ) ^ (-(2 * a / 5)) + (n : ℝ) ^ (-(9 * a / 10))))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => Mhat * (n : ℝ) ^ (-(a / 2))) Filter.atTop (nhds 0) := by sorry

end MetricTSPSublinear
