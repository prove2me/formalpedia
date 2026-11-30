-- Prove2me | Theorems.hex_df.hex_a9.Thm_GrothendieckBessel_probability_measures_compact
-- name    : GrothendieckBessel.probability_measures_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:19:56.073013+00:00
-- url     : https://prove2.me/theorems/dfa971e8-90c8-42ef-8342-bba36bb46883
-- title:
--   Grothendieck Bessel: probability measures compact
-- statement:
--   Compactness of probability measures on a
--   compact metrizable space.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L58-L62
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L58-L62

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel

theorem GrothendieckBessel.probability_measures_compact
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [T2Space X] [BorelSpace X] :
    CompactSpace (ProbabilityMeasure X) := by sorry
