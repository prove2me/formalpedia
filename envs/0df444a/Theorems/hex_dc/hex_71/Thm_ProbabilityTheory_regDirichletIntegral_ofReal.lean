-- Prove2me | Theorems.hex_dc.hex_71.Thm_ProbabilityTheory_regDirichletIntegral_ofReal
-- name    : ProbabilityTheory.regDirichletIntegral_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:45:22.878102+00:00
-- url     : https://prove2.me/theorems/dc716d15-bd70-45ed-a58d-d4095de476cc
-- title:
--   Probability Theory: reg Dirichlet Integral of Real
-- statement:
--   The regularized native complex Dirichlet integral is the probability expectation
--   divided by the Gamma factor of the total parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L103-L113
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L103-L113

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.regDirichletIntegral_ofReal [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (f : (ι → ℝ) → ℂ) :
    regDirichletIntegral (fun i ↦ (b i : ℂ)) f =
      (∫ u, f u ∂dirichletMeasure b) / Gamma (∑ i, (b i : ℂ)) := by sorry
