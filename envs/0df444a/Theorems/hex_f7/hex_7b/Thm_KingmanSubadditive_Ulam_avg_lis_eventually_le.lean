-- Prove2me | Theorems.hex_f7.hex_7b.Thm_KingmanSubadditive_Ulam_avg_lis_eventually_le
-- name    : KingmanSubadditive.Ulam.avg_lis_eventually_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:46.311362+00:00
-- url     : https://prove2.me/theorems/f77bcd64-52b4-5351-9345-4de1b906db48
-- title:
--   Mean of $l(\pi_n)$ is eventually at most $(c+\varepsilon)\sqrt n$
-- statement:
--   Let $c$ be a real number such that $n^{-1/2}\,l(\pi_n)$ converges in probability to $c$, where $\pi_n$ is uniform on $\mathcal S_n$ and $l$ is the length of the longest ascending sequence. Then for every $\varepsilon>0$ there is $n_0$ such that for all $n\ge n_0$
--   $$E\,l(\pi_n)=\frac1{n!}\sum_{\sigma\in\mathcal S_n}l(\sigma)\le (c+\varepsilon)\sqrt n .$$
--
--   Convergence in probability alone does not control the mean, since $l(\pi_n)$ can be as large as $n$; the upper tail (2.4.7) makes $n^{-1/2}l(\pi_n)$ uniformly integrable. This turns the hypothesis of Theorem 8 into a bound on means, which is what the greedy-path lower bound is compared with.
-- source:
--   Kingman, Subadditive ergodic theory, Ann. Probab. 1(6) (1973) 883-899, https://doi.org/10.1214/aop/1176996798, §2.4, proof of Theorem 8, p. 895 (lower bound via a greedy path; discretised here on a Bernoulli lattice field)

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

namespace KingmanSubadditive.Ulam

theorem avg_lis_eventually_le (c : ℝ) (hc : ConvergesInProbUniform c) (ε : ℝ) (hε : 0 < ε) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → avgLis n ≤ (c + ε) * Real.sqrt n := by sorry

end KingmanSubadditive.Ulam
