-- Prove2me | Theorems.hex_e0.hex_6e.Thm_RecoveryStorage3SUM_Tradeoff_isolation_tradeoff
-- name    : RecoveryStorage3SUM.Tradeoff.isolation_tradeoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:33:08.080393+00:00
-- url     : https://prove2.me/theorems/e06efe8d-5f86-570f-b444-0c842aa443be
-- title:
--   Lemma 4.7, generalized: $L\ge\lambda\theta$ and $K\ge a\log n/\log(\lambda/4)$ give failure $\le n^{-a}$
-- statement:
--   The tradeoff between the number of parts $L$ and the number of partitions $K$ in Lemma 4.7 (p.12). The paper fixes $L=6n^\delta\log^2n$, i.e. $\lambda=6$.
--
--   Let $n>1$ and $\theta=n^\delta\log^2n>0$. Let $\lambda>4$, and suppose each partition has $L\ge\lambda\theta$ parts. Let $a$ be real and let $K\ge a\log n/\log(\lambda/4)$. Then
--
--   $$\frac{4\theta}{L}\le\frac4\lambda\qquad\text{and}\qquad\Bigl(\frac4\lambda\Bigr)^{K}\le n^{-a}.$$
--
--   In the proof of Lemma 4.7, a first coordinate $a$ of $M_r$ shares its part with each of the at most $2\theta$ other first coordinates with probability at most $2/L$. So $a$ fails to be isolated in a fixed partition with probability at most $4\theta/L\le4/\lambda$, and it is isolated in none of $K$ independent partitions with probability at most $(4/\lambda)^K\le n^{-a}$. For $\lambda=6$ this is the paper's bound $(2/3)^K$. Larger $\lambda$, i.e. more FN structures per partition, allows fewer partitions $K$ for the same failure probability.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.7 ('a is isolated in a fixed partition with probability at least 1 - 4 n^delta log^2 n / L >= 1/3. The K partitions are drawn independently, so w.h.p a is isolated in some partition'), p.12, and Section 3 (L := 6 n^delta log^2 n, K = Theta(log n)), p.6; generalized to L >= lambda theta

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Generalized parameter tradeoff for Lemma 4.7, p.12 (the paper takes `λ = 6`): with
`L ≥ λ θ` parts (`θ = n^δ log² n`, `λ > 4`), a first coordinate fails to be isolated in a fixed
partition with probability at most `4θ/L ≤ 4/λ` (union bound over `≤ 2θ` others, each `≤ 2/L`), and
`K ≥ a log n / log(λ/4)` independent partitions make it isolated in none with probability at most
`(4/λ)^K ≤ n^{-a}`. -/
theorem isolation_tradeoff (n lam a K θ L : ℝ) (hn : 1 < n) (hlam : 4 < lam) (hθ : 0 < θ)
    (hL : lam * θ ≤ L) (hK : a * Real.log n / Real.log (lam / 4) ≤ K) :
    4 * θ / L ≤ 4 / lam ∧ (4 / lam) ^ K ≤ n ^ (-a) := by sorry

end RecoveryStorage3SUM.Tradeoff
