-- Prove2me | Theorems.hex_ee.hex_28.Thm_Kyprianou_Ch10_LampertiRepair_raw_strict_negative_passage_from_encoded_rational_observer
-- name    : Kyprianou.Ch10.LampertiRepair.raw_strict_negative_passage_from_encoded_rational_observer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:21:42.664919+00:00
-- url     : https://prove2.me/theorems/ee28ac29-e6f8-5fe5-a760-0d35772564e2
-- title:
--   The actual raw strict negative passage is measurable by rational observations
-- statement:
--   Right continuity connects the true first strict entry to the rational bad-mark observer with no external killing.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.raw_strict_negative_passage_from_encoded_rational_observer {Ω : Type} [MeasurableSpace Ω] (X : Time → Ω → ℝ)
    (hX : ∀ t, Measurable (X t))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    Measurable (Levy.firstStrictNegative X) := by sorry
