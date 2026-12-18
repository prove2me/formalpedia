-- Prove2me | Theorems.hex_e1.hex_ab.Thm_BudgetWelfare_theorem_5_greedyDecomp_two_approx
-- name    : BudgetWelfare.theorem_5_greedyDecomp_two_approx
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:42.580481+00:00
-- url     : https://prove2.me/theorems/e1ab36e8-9893-5288-939d-bb8c2a374afe
-- title:
--   Theorem 5 — UtilDecomp achieves at most $2 - 1/(n-1)$ times the welfare of GreedyDecomp
-- statement:
--   **Theorem 5.** For any profile with $n \ge 2$ voters, UtilDecomp achieves at most $2 - \frac{1}{n-1}$ times the welfare that GreedyDecomp achieves.
--
--   Stated for every decomposable allocation $a$ of $P \in \mathcal P_{n,m}$ ($n \ge 2$, $m \ge 2$): $w(a) \le (2 - \frac{1}{n-1})\, w(\mathrm{GreedyDecomp}(P))$. In particular this holds for the output of UtilDecomp under every tie-breaking.
--
--   Differences from the source:
--   - encoding: the welfare of UtilDecomp (some welfare-optimal decomposable allocation, arbitrary tie-breaking) → every decomposable allocation a of P; reason: equivalent: UtilDecomp's welfare is the maximum of w over decomposable allocations (attained, by compactness), so a bound for it is a bound for every decomposable a, and conversely
--   - encoding: "achieves at most c times the welfare" → w(a) ≤ c · w(GreedyDecomp(P)); reason: cross-multiplied ratio
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Theorem 5, p. 21 (PDF p. 22); proof pp. 21–23 (PDF pp. 22–24)

import Mathlib
import Definitions.hex_2d.hex_3f.Def_BudgetWelfare_GreedyDecomp
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Theorem 5** (arXiv:2602.23027v2, p. 21, PDF p. 22; proof pp. 22–23): for any profile with
`n ≥ 2` voters, UtilDecomp achieves at most `2 − 1/(n − 1)` times the welfare that GreedyDecomp
achieves.

Stated for every decomposable allocation `a` of `P` (in particular for every welfare-optimal one,
whatever the tie-breaking of UtilDecomp): `w(a) ≤ (2 − 1/(n−1)) · w(GreedyDecomp(P))`. -/
theorem theorem_5_greedyDecomp_two_approx (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (P : Profile n m) (a : Fin m → ℝ) (ha : IsDecomposable P a) :
    welfare P a ≤ (2 - 1 / ((n : ℝ) - 1)) * welfare P (greedyDecomp P) := by sorry

end BudgetWelfare
