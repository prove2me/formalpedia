-- Prove2me | Theorems.hex_f1.hex_d4.Thm_Helfgott_etaTwo_second_case_typeII_a2_book
-- name    : Helfgott.etaTwo_second_case_typeII_a2_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T04:47:36.266741+00:00
-- url     : https://prove2.me/theorems/f1d42b93-e946-5ea9-a6d4-2839e7cdf498
-- title:
--   Case (a) with z/U2 < 16q: Type II bound (typeII_a2).
-- statement:
--   Case (a) with z/U2 < 16q: Type II bound (typeII_a2). Under the second-case approximation hypotheses, with T = z^(1/3), L = log T, the Type II sum satisfies ||S_II|| <= 1.413 L sqrt L T^2 sqrt T.
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; ternary-goldbach MinorArcs/SecondFinal.lean typeII_second.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_typeII_a2_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hqa : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ))
    (h16 : z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ) < 16 * (q : ℝ)) :
    ‖typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
