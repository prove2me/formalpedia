-- Prove2me | Theorems.hex_fc.hex_e8.Thm_WeightedThreeSetPacking_Main_tongXu_approx
-- name    : WeightedThreeSetPacking.Main.tongXu_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:06:12.333156+00:00
-- url     : https://prove2.me/theorems/fce8b799-9c37-56c7-b5d4-5704d8da6f46
-- title:
--   The Tong–Xu algorithm is a $1.6908$-approximation
-- statement:
--   For every weighted 3-set packing input $I$, the output $A^+$ of the Tong–Xu algorithm (Algorithms 1–2) is a packing of the input family. Moreover, every optimum packing $O$ satisfies
--   $$w(O)\ \le\ \frac{4227}{2500}\,w(A^+) = 1.6908\,w(A^+),$$
--   with respect to the original rational weights.
--
--   This is the approximation half of Theorem 1.1. Together with the polynomial running time of the same algorithm, it gives the full theorem.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, Theorem 1.1 (p. 3); proof of the approximation guarantee and of the wrapper, §4.3, pp. 24–26

import Definitions.hex_3c.hex_9d.Def_WeightedThreeSetPacking_Main_Algorithm

namespace WeightedThreeSetPacking.Main

/-- Tong and Xu, arXiv:2610.10036v1, Theorem 1.1 (approximation guarantee), proof on pp. 24–26. -/
theorem tongXu_approx (I : Input) :
    Feasible I (outputFamily (tongXuAlgorithm I)) ∧
    ∀ O, Optimal I O →
      totalWeight I O ≤ (4227/2500 : ℝ) * totalWeight I (outputFamily (tongXuAlgorithm I)) := by sorry

end WeightedThreeSetPacking.Main
