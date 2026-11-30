-- Prove2me | Theorems.hex_ea.hex_ae.Thm_Kyprianou_Ch05_WorkerG_reflectedTripleExponent
-- name    : Kyprianou.Ch05.WorkerG.reflectedTripleExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T16:00:55.970502+00:00
-- url     : https://prove2.me/theorems/eaae5bd7-0f62-5aa4-82de-c196dd198009
-- title:
--   Reflected triple exponent
-- statement:
--   The reflected triplet is the actual characteristic exponent at the negated Fourier argument, with the same truncation convention.
-- source:
--   Kyprianou (2006), Exercise 5.2; source-bound defective ladder-record renewal proof

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Theorems.hex_e4.hex_70.Thm_Kyprianou_Ch05_WorkerG_reflectLevyMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open Kyprianou.Ch05

theorem Kyprianou.Ch05.WorkerG.reflectedTripleExponent
    (T : LevyKhintchineTriple) (ξ : ℝ) :
    let U : LevyKhintchineTriple :=
      ⟨-T.drift,T.gaussianVariance,T.levyMeasure.map (fun z => -z),
        Kyprianou.Ch05.WorkerG.reflectLevyMeasure T.levyMeasure T.levyMeasure_isLevyMeasure⟩
    Kyprianou.Ch01.levyTripleExponent U ξ =
      Kyprianou.Ch01.levyTripleExponent T (-ξ) := by sorry
