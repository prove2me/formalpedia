-- Prove2me | Theorems.hex_fc.hex_4b.Thm_Kyprianou_Ch08_StageB_cadlagCylinderJumpJointMeasurableV1
-- name    : Kyprianou.Ch08.StageB.cadlagCylinderJumpJointMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:49:00.377429+00:00
-- url     : https://prove2.me/theorems/fc4bef4d-367c-578b-ac97-889180e45513
-- title:
--   Cadlag Cylinder Jump Joint Measurable
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_2a.hex_1d.Thm_AvramDividend_Classical_avram_wave4_04b_joint_measurable_leftLim_of_joint_and_leftLimits
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.cadlagCylinderJumpJointMeasurableV1 :
    Measurable (fun p : ℝ≥0 × {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} =>
      p.2.1 p.1 - Function.leftLim p.2.1 p.1) := by sorry
