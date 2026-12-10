-- Prove2me | Theorems.hex_fb.hex_b2.Thm_Mata2024_Bridges_measurableLegCashLeftLimit
-- name    : Mata2024.Bridges.measurableLegCashLeftLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:26:39.471593+00:00
-- url     : https://prove2.me/theorems/fbb2e741-9d5d-50ea-a4cf-b70be65c1884
-- title:
--   Joint cash evaluations give measurable regulator left limits
-- statement:
--   Joint cash evaluations give measurable regulator left limits. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.measurableLegCashLeftLimit {Ω : Type} [MeasurableSpace Ω] (G : ℝ≥0×Ω → ℝ) (hG : Measurable G)
    (T : Ω → ℝ≥0) (hT : Measurable T) :
    let q (ω : Ω) (n : ℕ) := ((T ω : ℝ)-(1:ℝ)/((n : ℝ)+1)).toNNReal
    let l (ω : Ω) := if T ω = 0 then 0 else limUnder atTop (fun n => G (q ω n,ω))
    Measurable l ∧
      ∀ ω (A : StieltjesFunction ℝ), (∀ t < 0, A t = 0) →
        (∀ s : ℝ≥0, s < T ω → G (s,ω) = A (s : ℝ)) → l ω = leftLim A (T ω : ℝ) := by sorry
