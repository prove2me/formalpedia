-- Prove2me | Theorems.hex_fa.hex_dc.Thm_e7_real_clock_path_measurable
-- name    : e7_real_clock_path_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T06:54:09.46771+00:00
-- url     : https://prove2.me/theorems/fadc1415-84d7-4b95-95ba-a9f13b464176
-- title:
--   e7_real_clock_path_measurable
-- statement:
--   Automatically extracted helper theorem e7_real_clock_path_measurable from oversized parent candidate dcd953a23f725a070ac191cef4ddb58557fddc058de13b87b62b5edcb2f71a48.
-- source:
--   candidate-decomposition:e7f29b55-7342-4ff0-afdb-be23ceaf9cb9:dcd953a23f725a070ac191cef4ddb58557fddc058de13b87b62b5edcb2f71a48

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
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology
open EthierKurtz Classical

theorem e7_real_clock_path_measurable
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → E) (g : E → ℝ)
    (hX : Measurable (Function.uncurry X)) (hg : Measurable g)
    (hclock : Measurable (fun z : ℝ × Ω => (z.1.toNNReal, z.2))) :
    Measurable (Function.uncurry (fun (w : ℝ) (ω : Ω) => g (X w.toNNReal ω))) := by sorry
