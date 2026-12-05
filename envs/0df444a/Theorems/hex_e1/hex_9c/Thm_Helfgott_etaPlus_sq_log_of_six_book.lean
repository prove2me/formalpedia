-- Prove2me | Theorems.hex_e1.hex_9c.Thm_Helfgott_etaPlus_sq_log_of_six_book
-- name    : Helfgott.etaPlus_sq_log_of_six_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T11:12:29.565995+00:00
-- url     : https://prove2.me/theorems/e19c3241-d285-5cb5-a29e-8009ca9e078e
-- title:
--   Closed form of the eta-plus squared log integral from the six-piece decomposition
-- statement:
--   ## Pure arithmetic assembly of the closed form
--
--   Assume the six-piece decomposition of the logarithmic $\eta_+$ integral and the
--   explicit bounds on its six coefficients. Then
--
--   $$
--   \left|\int_0^\infty \eta_+(t)^2\log(xt)\,dt
--    -\bigl(0.640206\log x-0.021095\bigr)\right|
--    \le 1.95\cdot10^{-6}\log x + 5.3\cdot10^{-7}.
--   $$
--
--   The proof only uses $\log x\ge 0$ and linear arithmetic: the $\log x$ coefficient
--   is at most $8.77\cdot10^{-7}$ and the constant at most $5.01\cdot10^{-7}$.
-- source:
--   calr3/ternary-goldbach MajorArcs/EtaPlusSqLog.lean (final nlinarith assembly).

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib
open Real MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaPlus_sq_log_of_six_book {x A B C0 C1 Q0 Q1 : ℝ} (hx : (1 : ℝ) ≤ x)
    (hEq :     (∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) =
      Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1)
    (hA1 : 0.640205997 ≤ A) (hA2 : A ≤ 0.640205998)
    (hB1 : -0.02109479 ≤ B) (hB2 : B ≤ -0.02109477)
    (hC0 : |C0| ≤ (6069 : ℝ) / 16000000000)
    (hC1 : |C1| ≤ (743 : ℝ) / 8000000000)
    (hQ0a : 0 ≤ Q0) (hQ0b : Q0 ≤ (23 : ℝ) / 200000000)
    (hQ1 : |Q1| ≤ (851 : ℝ) / 10000000000) :
    |(∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) -
        (0.640206 * Real.log x - 0.021095)| ≤
      1.95e-6 * Real.log x + 5.3e-7 := by sorry

end Helfgott
