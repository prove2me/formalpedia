-- Prove2me | Theorems.hex_f7.hex_57.Thm_Helfgott_etaTwo_second_case_book
-- name    : Helfgott.etaTwo_second_case_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T01:28:07.959388+00:00
-- url     : https://prove2.me/theorems/f7573845-00fc-58cb-9a71-819d414a26b7
-- title:
--   Theorem 3.1.1, second case: $q>x^{1/3}/6\Rightarrow\|S_{\eta_2}(\alpha,x)\|\le 0.276\,x^{5/6}(\log x)^{3/2}+1234\,x^{2/3}\log x$
-- statement:
--   ## Theorem 3.1.1, second case
--
--   Let $x\ge2.16\cdot10^{20}$, and suppose
--   $$2\alpha\equiv\frac aq+\frac{\delta}{x}\pmod 1,\quad (a,q)=1,\quad q\le\tfrac34 x^{2/3},\quad \frac{|\delta|}{x}\le\frac{1}{q\cdot\tfrac34 x^{2/3}},$$
--   with $q>x^{1/3}/6$. Then
--   $$\|S_{\eta_2}(\alpha,x)\|\;\le\;0.276\,x^{5/6}(\log x)^{3/2}+1234\,x^{2/3}\log x.$$
--
--   **Role.** The second conjunct of [H, Theorem 3.1.1] ([H, §6.3.2]): when the denominator is large, one re-approximates and uses the $L^2$/large-sieve bound, giving the above weaker but denominator-free estimate. This is exactly the second-case term appearing in the definition of `hfunbook`.
--
--   **Proof content.** The case split `second_case_split` and the Type I/II bounds; two corrections to [H]'s argument are recorded in `NOTES.md`.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/PointwiseBound.lean` theorem `theorem_3_1_1` (second conjunct), `SecondFinal.lean` theorem `theorem_3_1_1_second`.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/PointwiseBound.lean theorem_3_1_1 (second case); SecondFinal.lean theorem_3_1_1_second

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      0.276 * z ^ (5 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) +
        1234 * z ^ (2 / 3 : ℝ) * Real.log z := by sorry

end Helfgott
