-- Prove2me | Theorems.hex_ef.hex_24.Thm_ProbabilityTheory_memLp_dirichletMeasure_coordinate
-- name    : ProbabilityTheory.memLp_dirichletMeasure_coordinate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:39.059469+00:00
-- url     : https://prove2.me/theorems/ef24cab3-8ab1-5f4a-82e2-fba364c6ca6e
-- title:
--   Probability Theory: mem Lp dirichlet Measure coordinate
-- statement:
--   Every Dirichlet coordinate belongs to every `Lᵖ` space on the positive parameter domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L216-L221
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L216-L221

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

theorem ProbabilityTheory.memLp_dirichletMeasure_coordinate
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (i : ι) (p : ℝ≥0∞) :
    MemLp (fun u : ι → ℝ => u i) p (dirichletMeasure b) := by sorry
