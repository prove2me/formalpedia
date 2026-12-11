-- Prove2me | Theorems.hex_f9.hex_65.Thm_Mata2024_Bridges_regulatorSpliceAtPositiveTime
-- name    : Mata2024.Bridges.regulatorSpliceAtPositiveTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.151047+00:00
-- url     : https://prove2.me/theorems/f9656719-859e-52a2-9b5a-e342081eebb3
-- title:
--   Regulator Splice At Positive Time
-- statement:
--   Regulator Splice At Positive Time. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.regulatorSpliceAtPositiveTime (T : ℝ≥0) (hT : 0 < T) (A B : ℝ≥0→ℝ)
    (hA : Monotone A) (ha : 0 ≤ A 0) (hAc : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hB : Monotone B) (hb : 0 ≤ B 0) (hBc : ∀ t, ContinuousWithinAt B (Ici t) t) :
    let l := leftLim (fun a : ℝ => A a.toNNReal) (T:ℝ)
    let C (t : ℝ≥0) := if t<T then A t else l+B (t-T)
    Monotone C ∧ 0 ≤ C 0 ∧ (∀ t, ContinuousWithinAt C (Ici t) t) ∧
      leftLim (fun a : ℝ => C a.toNNReal) (T:ℝ) = l ∧
      ∀ t, C (T+t)-l = B t := by sorry
