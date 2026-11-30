-- Prove2me | Theorems.hex_f0.hex_ec.Thm_RecoveryStorage3SUM_Tradeoff_min_run_is_count
-- name    : RecoveryStorage3SUM.Tradeoff.min_run_is_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:38:35.173982+00:00
-- url     : https://prove2.me/theorems/f0ecfc1e-dc3a-544b-a4bf-592a1ab6467a
-- title:
--   Claim 4.9, strengthened: $\min_j z_j(c)=\mathrm{count}_{A'\times B'}(c)$
-- statement:
--   The minimum over runs is the exact count. This strengthens the answer rule after Claim 4.9 (p.13).
--
--   Fix a target $c$. For each run $j<J$ let $z_j=z_j(c)=\mathrm{cong}_j(r)-|\{(a,b)\in\mathrm{out}\cap(A'\times B'):a+b\ne c\}|$ be the value the query procedure computes, and let $\mathrm{count}=\mathrm{count}_{A'\times B'}(c)$ be the number of pairs $(a,b)\in A'\times B'$ with $a+b=c$. Suppose that
--
--   1. $z_j\ge\mathrm{count}$ for every run $j$ (Claim 4.9), and
--   2. $z_{j_0}=\mathrm{count}$ for some run $j_0$ (a run that is clean for $c$ and recovers all of $M_r$, which exists after a successful preprocessing by Corollary 4.11).
--
--   Then $\mathrm{count}$ is the least element of $\{z_j:j<J\}$:
--
--   $$\min_{j<J}z_j(c)=\mathrm{count}_{A'\times B'}(c).$$
--
--   The paper uses only the consequence that $\min_jz_j(c)>0$ if and only if $\mathrm{count}(c)>0$, which gives the yes/no answer. The equality says more. After a successful preprocessing, the same data structure, with the same space $\tilde O(n^{2-\varepsilon})$ and query time $\tilde O(n^{3/2+\varepsilon})$, reports the exact number of representations $c=a+b$ with $a\in A'$, $b\in B'$, for every target. So it also solves the counting version of preprocessed 3SUM.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, Claim 4.9 and the answer rule ('Answer yes for c iff min_j z_j(c) > 0'), p.13, with Corollary 4.11, p.13, and Section 3.3, p.9; strengthened to an exact count

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Strengthening of the answer rule after Claim 4.9, p.13: if every run satisfies
`z_j(c) ≥ count_{A'×B'}(c)` (Claim 4.9) and some run is exact (Corollary 4.11), then the minimum
`min_j z_j(c)` is not only positive iff `count(c) > 0` but *equal* to `count_{A'×B'}(c)`; so the
same data structure answers the counting version of preprocessed 3SUM. -/
theorem min_run_is_count (J : ℕ) (z : Fin J → ℤ) (count : ℤ) (hz : ∀ j, count ≤ z j)
    (hex : ∃ j, z j = count) :
    IsLeast (Set.range z) count := by sorry

end RecoveryStorage3SUM.Tradeoff
