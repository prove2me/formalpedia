-- Prove2me | Theorems.hex_e6.hex_da.Thm_Noba2021_Bridges_commonStieltjesCorrection
-- name    : Noba2021.Bridges.commonStieltjesCorrection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:33:54.151936+00:00
-- url     : https://prove2.me/theorems/e6da6487-e78e-5e80-822f-fe491c1cd39b
-- title:
--   Subtracting dominated cumulative Stieltjes mass preserves monotonicity
-- statement:
--   On a finite interval, subtracting the cumulative mass of any dominated measure preserves regulator monotonicity.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.commonStieltjesCorrection (A : StieltjesFunction ℝ) (μ : Measure ℝ) (hμ : μ ≤ A.measure)
    (c t : ℝ) :
    let m (u : ℝ) := (μ (Ioc c u)).toReal
    MonotoneOn (fun u => A u - m u) (Icc c t) := by sorry
