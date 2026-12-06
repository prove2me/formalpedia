-- Prove2me | Theorems.hex_de.hex_55.Thm_Kyprianou_Ch09_B1_sourceBoundedStoppedPositionMaximumMeasurableV1
-- name    : Kyprianou.Ch09.B1.sourceBoundedStoppedPositionMaximumMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:20:56.75862+00:00
-- url     : https://prove2.me/theorems/de55cf5f-7a92-532d-9f9a-23a6797492e9
-- title:
--   Measurability of bounded stopped position and running maximum
-- statement:
--   On the actual source filtration the position and running maximum evaluated at a bounded stopping time give a measurable past state, using countable path reconstruction.
-- source:
--   Kyprianou (2006), Chapter 9, original-measure Russian-option resolvent.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
import Mathlib.Probability.Process.Stopping
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology Pointwise Classical
open Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The position and running maximum evaluated at any bounded observation time A
that is measurable in the source past F(t) are also F(t)-measurable.
The observation need not itself be a stopping time. -/

theorem Kyprianou.Ch09.B1.sourceBoundedStoppedPositionMaximumMeasurableV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (x : ℝ) (hx : 0 ≤ x) (t : ℝ≥0)
    (A : Ω → ℝ≥0) (hA : Measurable[F t] A) (hB : ∀ w, A w ≤ t) :
    Measurable[F t] (fun w => (X (A w) w, max x (pathSupAt X (↑(A w) : WithTop ℝ≥0) w))) := by sorry
