-- Prove2me | Theorems.hex_ea.hex_b7.Thm_ProbabilityTheory_measurable_dirichletPdf
-- name    : ProbabilityTheory.measurable_dirichletPdf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:36:38.281889+00:00
-- url     : https://prove2.me/theorems/eab7ba3b-c438-4901-809e-49742a4c30eb
-- title:
--   Probability Theory: measurable dirichlet Pdf
-- statement:
--   The (ENNReal) Dirichlet density is a measurable function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L78-L81
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L78-L81

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.measurable_dirichletPdf (b : ι → ℝ) :
    Measurable (dirichletPdf b) := by sorry
