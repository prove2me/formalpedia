-- Prove2me | Theorems.hex_df.hex_5b.Thm_RecoveryStorage3SUM_Tradeoff_domain_total_prep
-- name    : RecoveryStorage3SUM.Tradeoff.domain_total_prep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:16:19.38223+00:00
-- url     : https://prove2.me/theorems/df5b383a-57d2-57e8-8739-c68bd2cdfcd3
-- title:
--   Theorem 1.1 preprocessing: $JK\cdot 2Lp\le 24c_Jc_K n^2\log^7 n$
-- statement:
--   Total domain size of the FN structures, the $\tilde O(n^2)$ preprocessing time of Theorem 1.1, p.2, via the construction time of Lemma 2.3, p.6.
--
--   Let $n>1$, and let $J,K,Lp\ge0$ be reals with
--
--   $$J\le c_J\log n,\qquad K\le c_K\log n,\qquad Lp\le12\,n^2\log^5n .$$
--
--   Then
--
--   $$J\,K\,(2Lp)\le24\,c_Jc_K\,n^2\log^7n .$$
--
--   The data structure has $J=\Theta(\log n)$ runs, each with $K=\Theta(\log n)$ partitions of $L$ parts, and one FN structure on the domain $[2p]$ per part. The domains therefore total $JK\cdot2Lp$ points, where $Lp\le12n^2\log^5n$ by the choice of $L$ and $p$. By Lemma 2.3 each structure is constructed in $\tilde O(N+S)$ time with $N=2p$, so the domain part of the construction is $\tilde O(n^2)$ time, consistent with the $\tilde O(n^2)$ preprocessing time in Theorem 1.1.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Theorem 1.1 ('whose preprocessing runs in O~(n^2) time'), p.2; Lemma 2.3 (construction 'in O~(N+S) time'), p.6; Figure 2 (J runs, K partitions, L FN structures), p.8

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Theorem 1.1 ("whose preprocessing runs in `Õ(n²)` time") via Lemma 2.3 (construction time
`Õ(N + S)`): the domains of the `J K L` FN structures, each of size `N = 2p`, have total size
`J K (2 L p)`; with `J ≤ c_J log n`, `K ≤ c_K log n` and `L p ≤ 12 n² log⁵ n` this is at most
`24 c_J c_K n² log⁷ n`. -/
theorem domain_total_prep (n J K Lp cJ cK : ℝ) (hn : 1 < n) (hJ0 : 0 ≤ J) (hK0 : 0 ≤ K)
    (hLp0 : 0 ≤ Lp) (hJ : J ≤ cJ * Real.log n) (hK : K ≤ cK * Real.log n)
    (hLp : Lp ≤ 12 * n ^ (2 : ℝ) * Real.log n ^ 5) :
    J * K * (2 * Lp) ≤ 24 * cJ * cK * n ^ (2 : ℝ) * Real.log n ^ 7 := by sorry

end RecoveryStorage3SUM.Tradeoff
