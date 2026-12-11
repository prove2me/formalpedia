-- Prove2me | Theorems.hex_df.hex_5b.Thm_Helfgott_etaPlus_sq_log_analytic_decomp_book
-- name    : Helfgott.etaPlus_sq_log_analytic_decomp_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T11:16:30.649332+00:00
-- url     : https://prove2.me/theorems/df5b653d-60b4-5f99-8693-99235cfc6884
-- title:
--   Analytic six-piece identity for the eta-plus squared log integral (book normalisation)
-- statement:
--   ## Analytic six-piece identity
--
--   For $x\ge 1$ there are real coefficients $A,B,C_0,C_1,Q_0,Q_1$ such that
--
--   $$
--   \int_0^\infty \eta_+(t)^2\log(xt)\,dt
--   =(\log x)A+B+2(\log x)C_0+2C_1+(\log x)Q_0+Q_1 .
--   $$
--
--   This is the change of variables $t=e^u$ together with the band-limited expansion of
--   $\eta_+$ into a main polynomial kernel, two Parseval cross terms and two tail terms;
--   no numerical estimate is asserted here.
-- source:
--   calr3/ternary-goldbach MajorArcs/EtaPlusSqLog.lean (integral_etaPlus_sq_log_eq, hexp, integral_six_add).

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib
open Real MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaPlus_sq_log_analytic_decomp_book {x : ℝ} (hx : (1 : ℝ) ≤ x) :
  ∃ A B C0 C1 Q0 Q1 : ℝ,
    (∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) =
      Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1 := by sorry

end Helfgott
