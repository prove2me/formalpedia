-- Prove2me | Theorems.hex_e3.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_tilted_cycle_on_complete_source
-- name    : Kyprianou.Ch08.StageB.strict_tilted_cycle_on_complete_source
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:45:17.710672+00:00
-- url     : https://prove2.me/theorems/e31a82c9-69b7-50f8-811d-85d42c43f1f1
-- title:
--   Generalised Z strict two-sided lower exit on a complete source
-- statement:
--   For the actual source path and any finite real moment tilt, the strict lower exit before the upper barrier has integrable reward with the generalised Z difference.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_fe.hex_cc.Thm_Kyprianou_Ch08_StageB_source_tilted_two_sided_terminal_balance
import Theorems.hex_95.hex_db.Thm_Kyprianou_Ch08_StageB_tilted_cycle_reward_from_killed_balance
import Theorems.hex_b4.hex_b3.Thm_Kyprianou_Ch08_StageB_two_sided_terminal_exits_split
import Theorems.hex_f2.hex_f0.Thm_Kyprianou_Ch08_StageB_strict_cycle_exit_payoffs_measurable
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_16.hex_df.Thm_Kyprianou_Ch08_StageB_source_result81_upper_exit_ratio
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.strict_tilted_cycle_on_complete_source (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (q θ r b : ℝ) (hq : 0 ≤ q) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P) :
    let G := generalisedZ (q - ψ θ) θ (W q)
    Integrable (strictDownTiltedCyclePayoff D.X q θ r b) P ∧
      (∫ w, strictDownTiltedCyclePayoff D.X q θ r b w ∂P) =
        G r - W q r / W q b * G b := by sorry
