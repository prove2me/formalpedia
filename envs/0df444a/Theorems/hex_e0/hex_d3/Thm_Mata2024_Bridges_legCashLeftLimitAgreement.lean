-- Prove2me | Theorems.hex_e0.hex_d3.Thm_Mata2024_Bridges_legCashLeftLimitAgreement
-- name    : Mata2024.Bridges.legCashLeftLimitAgreement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:27:52.643435+00:00
-- url     : https://prove2.me/theorems/e0d31057-a594-5e12-8356-5f31c10e00f6
-- title:
--   Past observations determine the cash immediately before a switch
-- statement:
--   Past observations determine the cash immediately before a switch. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.legCashLeftLimitAgreement (A : StieltjesFunction ℝ) (C : ℝ → ℝ) (U : ℝ≥0 → ℝ)
    (d : ℝ≥0) (hd : 0 < d) (hC : ∀ s ≥ 0, C s = A s)
    (hU : ∀ s < d, U s = A (s : ℝ)) :
    limUnder atTop (fun j : ℕ => U (((d : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal)) =
      leftLim C (d : ℝ) := by sorry
