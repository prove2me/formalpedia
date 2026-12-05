-- Prove2me | Theorems.hex_ff.hex_88.Thm_Kyprianou_Ch08_StageB_finite_stop_whole_future_path_law
-- name    : Kyprianou.Ch08.StageB.finite_stop_whole_future_path_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:20.630938+00:00
-- url     : https://prove2.me/theorems/ff887522-b910-5a0f-995e-edcd0bd01b74
-- title:
--   A finite Lévy stopping time preserves the whole restarted path law
-- statement:
--   On the completed natural filtration of a continuous real Lévy process with measurable coordinates, the process restarted at any finite stopping time, with its value there subtracted, has the original raw path law.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch03

/-- Whole shifted path law at a finite stopping time, as a direct
projection of the strong Markov law. -/

theorem Kyprianou.Ch08.StageB.finite_stop_whole_future_path_law {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsLevyProcess B P) (hNat : IsCompletedNaturalFiltration P B F)
    (hMeas : ∀ t, Measurable (B t))
    (hCont : ∀ w, Continuous (fun t => B t w))
    (τ : Ω → ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) :
    Measurable (fun w t => B (τ w + t) w - B (τ w) w) ∧
    P.map (fun w t => B (τ w + t) w - B (τ w) w) = P.map (fun w t => B t w) := by sorry
