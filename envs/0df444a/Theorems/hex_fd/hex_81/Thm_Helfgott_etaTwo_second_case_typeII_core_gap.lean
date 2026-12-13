-- Prove2me | Theorems.hex_fd.hex_81.Thm_Helfgott_etaTwo_second_case_typeII_core_gap
-- name    : Helfgott.etaTwo_second_case_typeII_core_gap
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T04:38:40.468741+00:00
-- url     : https://prove2.me/theorems/fd81a060-4720-5639-93c9-9fae04e3f299
-- title:
--   Type II second-case analytic core (gap): ||S_II|| <= 1.413 L sqrt L T^2 sqrt T
-- statement:
--   Analytic/numerical core of the second-choice Type II bound in Helfgott \S6.3.2: with $T=z^{1/3}$ and $L=\log T$, $\|S_{II}(\alpha,z,\lfloor 1225T\rfloor,\lfloor T/3\rfloor)\|\le 1.413\,L\sqrt L\,T^2\sqrt T$ under the second-case approximation hypotheses. Kernel gap after isolating the Rame-Mobius input.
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

theorem etaTwo_second_case_typeII_core_gap (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
