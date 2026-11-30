-- Prove2me | Theorems.hex_e1.hex_7a.Thm_e7_forward_eq_primitive
-- name    : e7_forward_eq_primitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T07:13:27.088578+00:00
-- url     : https://prove2.me/theorems/e17a98ee-e0b0-4216-a001-b92373aeb55c
-- title:
--   e7_forward_eq_primitive
-- statement:
--   Automatically extracted helper theorem e7_forward_eq_primitive from oversized parent candidate d2db63e11137724e20a853341a1bdaf5fcb4948fbdc6225faa463eef688991cc.
-- source:
--   candidate-decomposition:e7f29b55-7342-4ff0-afdb-be23ceaf9cb9:d2db63e11137724e20a853341a1bdaf5fcb4948fbdc6225faa463eef688991cc

import Definitions.hex_b6.hex_dc.Def_auto_M04_6e37b463_SolvesMartingaleProblem
import Definitions.hex_2f.hex_a1.Def_auto_M04_6e37b463_UniformBoundedFunction
import Definitions.hex_10.hex_a5.Def_auto_M04_6e37b463_processPast
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Definitions.hex_a0.hex_cb.Def_e7_forward_primitive
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology
open EthierKurtz Classical

theorem e7_forward_eq_primitive (qf qg : ℝ → ℝ)
    (hweak : ∀ t, 0 ≤ t →
      qf t - qf 0 = ∫ s in (0 : ℝ)..t, qg s) :
    ∀ t, 0 ≤ t → qf t = e7_forward_primitive (qf 0) qg t := by sorry
