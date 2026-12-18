-- Prove2me | Theorems.hex_fc.hex_53.Thm_NudgeCongestion_level_augmentation
-- name    : NudgeCongestion.level_augmentation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:14:51.420513+00:00
-- url     : https://prove2.me/theorems/fc53420f-4c1b-5dbd-adcd-aec213448990
-- title:
--   Level-$t$ augmenting move for prefix coverage
-- statement:
--   This is the single augmenting step behind the coverage results of Appendix B: one alternating path, read at a fixed coverage level $t$.
--
--   Let $Z$ be the desirable-match matrix, $C$ a capacity vector, and let $X^\star$ and $X$ be allocations feasible for $Z, C$. Write $k_i(Y)$ for the number of nudges student $i$ receives under $Y$ and $\mathrm{Cov}_r(Y)$ for the number of students with at least $r$ nudges. Fix $t \in \mathbb N$ and suppose
--   $$\sum_{r=1}^{t}\mathrm{Cov}_r(X^\star) < \sum_{r=1}^{t}\mathrm{Cov}_r(X).$$
--   Then there are an allocation $X'$ feasible for $Z, C$ and a student $i_0$ with $k_{i_0}(X^\star) < t$ such that one of the following holds:
--
--   1. $k_{i_0}(X') = k_{i_0}(X^\star) + 1$ and $k_i(X') = k_i(X^\star)$ for every other student $i$;
--   2. there is a student $l$ with $k_l(X^\star) > t$ such that $k_{i_0}(X') = k_{i_0}(X^\star) + 1$, $k_l(X') = k_l(X^\star) - 1$, and $k_i(X') = k_i(X^\star)$ for every other student $i$.
--
--   In words: if some feasible allocation beats $X^\star$ in the $t$-th prefix sum of coverage, then $X^\star$ can be modified along one alternating path so that a student below level $t$ gains a nudge, paid for either by free program capacity or by a student above level $t$. For $t = 1$ this is Step 4-5 of the proof of Theorem B.2 (a path from an uncovered student to a student with at least two nudges); for general $t$ it is the exchange step that makes concave-optimal allocations prefix-maximal (Theorem B.1). Combined with the utility change $u(k_{i_0}+1)-u(k_{i_0}) - (u(k_l)-u(k_l-1))$, it shows that a concave optimum admits no such move.
--
--   **Formalization Note** The two cases are stated through the degree vectors $k(\cdot)$, with case 2 written as $k_i(X') + [i = l] = k_i(X^\star) + [i = i_0]$ for all $i$ to avoid natural-number subtraction. The prefix sum $\sum_{r=1}^t \mathrm{Cov}_r$ is the sum over `Finset.Icc 1 t`, as in the definition of prefix-maximal coverage.
-- source:
--   Chiang et al., Personalized Recommendations Without Inducing Congestion, arXiv:2610.08275v1, Appendix B, proof of Theorem B.2 Steps 3-5 (pp. 36-38, alternating paths) and the coverage inequality in the proof of Theorem B.1 (p. 31)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov

namespace NudgeCongestion

/-- Level-`t` augmenting move (the alternating-path step in the proofs of Theorems B.1 and B.2,
arXiv:2610.08275v1, Appendix B, pp. 31-38).  If a feasible `Xs` has a smaller `t`-th prefix
coverage `∑_{r=1}^t Cov_r` than some feasible `X`, then there is a feasible `X'` obtained from
`Xs` by giving one more nudge to a student `i0` with `k_{i0}(Xs) < t`, and either changing
nothing else or taking one nudge away from a student `l` with `k_l(Xs) > t`. -/
theorem level_augmentation {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (C : J → ℕ) (Xs X : Finset (S × J))
    (hXs : IsFeasible Z C Xs) (hX : IsFeasible Z C X) (t : ℕ)
    (h : ∑ r ∈ Finset.Icc 1 t, Cov r Xs < ∑ r ∈ Finset.Icc 1 t, Cov r X) :
    ∃ (X' : Finset (S × J)) (i0 : S), IsFeasible Z C X' ∧ numNudges Xs i0 < t ∧
      ((∀ i, numNudges X' i = numNudges Xs i + if i = i0 then 1 else 0) ∨
       ∃ l, t < numNudges Xs l ∧
         ∀ i, numNudges X' i + (if i = l then 1 else 0) =
           numNudges Xs i + if i = i0 then 1 else 0) := by sorry

end NudgeCongestion
