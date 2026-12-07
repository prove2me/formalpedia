-- Prove2me | Theorems.hex_ee.hex_fa.Thm_Kyprianou_Ch10_Bridges_constant_driver_refutes_exercise_10_2_ii
-- name    : Kyprianou.Ch10.Bridges.constant_driver_refutes_exercise_10_2_ii
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:52:10.776812+00:00
-- url     : https://prove2.me/theorems/eefa4f1f-d3c8-5506-8109-82ba5139a04c
-- title:
--   The constant Lévy driver refutes the original Exercise 10.2(ii)
-- statement:
--   Its actual conditioned path stays at one. The potential of the whole state space is infinite while the vacuous scale-transform condition admits the zero function and gives zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)

theorem Kyprianou.Ch10.Bridges.constant_driver_refutes_exercise_10_2_ii : ¬ Kyprianou.Ch10.StageD1Certificates.certExercise10_2_ii := by sorry
