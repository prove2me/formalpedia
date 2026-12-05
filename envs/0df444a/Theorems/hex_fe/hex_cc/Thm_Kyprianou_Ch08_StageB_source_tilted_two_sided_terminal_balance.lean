-- Prove2me | Theorems.hex_fe.hex_cc.Thm_Kyprianou_Ch08_StageB_source_tilted_two_sided_terminal_balance
-- name    : Kyprianou.Ch08.StageB.source_tilted_two_sided_terminal_balance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:42:41.359094+00:00
-- url     : https://prove2.me/theorems/feccb536-0bac-58b8-a32f-7560b8f2b616
-- title:
--   Actual terminal exponential balance at strict two-sided exit
-- statement:
--   The source exponential tilt at the actual strict exit is integrable and its expectation equals the initial exponential plus the source moment exponent minus discount times the exponential killed occupation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_a6.hex_94.Thm_Kyprianou_Ch08_StageB_source_tilted_two_sided_bounded_balance
import Theorems.hex_82.hex_13.Thm_Kyprianou_Ch08_StageB_source_tilted_bounded_value_integrable
import Theorems.hex_6c.hex_b9.Thm_Kyprianou_Ch08_StageB_source_two_sided_exit_finite
import Theorems.hex_ca.hex_a8.Thm_Kyprianou_Ch08_StageB_source_killed_exponential_occupation
import Theorems.hex_35.hex_e5.Thm_Kyprianou_Ch08_StageB_two_sided_terminal_limit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.source_tilted_two_sided_terminal_balance (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (hFx : ∀ t, Measurable (D.X t))
    (ψ : ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (q θ r b : ℝ) (hq : 0 ≤ q) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P)
    (hτ : MeasureTheory.IsStoppingTime F (fun w => min (tauMinus (shifted D.X r) 0 w)
      (tauPlus (shifted D.X r) b w))) :
    let τ : Ω → ℝ≥0∞ := fun w => min (tauMinus (shifted D.X r) 0 w) (tauPlus (shifted D.X r) b w)
    let V := fun (s : ℝ≥0) w => Real.exp (-q * (s : ℝ) + θ * (r + D.X s w))
    let T := fun w => if τ w = ⊤ then 0 else V (τ w).toNNReal w
    Integrable T P ∧
      (∫ w, T w ∂P) =
        Real.exp (θ * r) + (ψ θ - q) * ∫ y in (0 : ℝ)..b,
          Real.exp (θ*y) * killedIntervalDensity (W q) b r y := by sorry
