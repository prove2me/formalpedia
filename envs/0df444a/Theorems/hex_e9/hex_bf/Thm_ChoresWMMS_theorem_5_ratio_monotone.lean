-- Prove2me | Theorems.hex_e9.hex_bf.Thm_ChoresWMMS_theorem_5_ratio_monotone
-- name    : ChoresWMMS.theorem_5_ratio_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:04:18.038021+00:00
-- url     : https://prove2.me/theorems/e9bfe4d1-9a6d-5697-b447-8782d93ca073
-- title:
--   Theorem 5 ratio $\alpha_n=\frac12+\sqrt{\frac54-\frac1n}$: increasing, $1<\alpha_n<\frac{1+\sqrt5}{2}<2$
-- statement:
--   This records the shape of the lower bound of Theorem 5 as a function of the number of agents (Section 5.2).
--
--   For $n\ge 1$ let
--   $$\alpha_n=\frac{n+\sqrt{5n^2-4n}}{2n}$$
--   be the ratio of Theorem 5. Then:
--
--   1. $\alpha_n=\dfrac12+\sqrt{\dfrac54-\dfrac1n}$ for every $n\ge1$;
--   2. $\alpha_n<\alpha_{n+1}$ for every $n\ge1$, so the bound strictly increases with the number of agents;
--   3. for every $n\ge2$,
--   $$1<\alpha_n<\frac{1+\sqrt5}{2}<2 .$$
--
--   These facts make precise the paper's remark that the instance of Theorem 5, "although it is weaker than Theorem 4 in the worst case, … provides a lower bound for any number of agents". For each $n\ge2$ the bound $\alpha_n$ is nontrivial ($>1$), it grows with $n$, and it stays below the golden ratio and hence below the bound $2-\epsilon$ of Theorem 4 for small $\epsilon$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 5.2, p. 17: 'we present a more general instance below. Although it is weaker than Theorem 4 in the worst case, it provides a lower bound for any number of agents. Theorem 5. For any number of agents n >= 2, there exists an instance in which no allocation achieves better than (n + sqrt(5n^2 - 4n))/(2n)-WMMS.'

import Mathlib

namespace ChoresWMMS

theorem theorem_5_ratio_monotone :
    (∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n) =
        1 / 2 + Real.sqrt (5 / 4 - 1 / n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n) <
        (((n + 1 : ℕ) : ℝ) + Real.sqrt (5 * ((n + 1 : ℕ) : ℝ) ^ 2 - 4 * ((n + 1 : ℕ) : ℝ))) /
          (2 * ((n + 1 : ℕ) : ℝ))) ∧
    (∀ n : ℕ, 2 ≤ n →
      1 < ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n) ∧
      ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n) < (1 + Real.sqrt 5) / 2 ∧
      (1 + Real.sqrt 5) / 2 < 2) := by sorry

end ChoresWMMS
