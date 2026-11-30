-- Prove2me | Theorems.hex_f1.hex_d9.Thm_DirichletTransform_contDiffNear_div_powerPartitionDenom
-- name    : DirichletTransform.contDiffNear_div_powerPartitionDenom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:00.879109+00:00
-- url     : https://prove2.me/theorems/f1d964d4-c2a2-43f4-bf14-284364d2657e
-- title:
--   Dirichlet Transform: cont Diff Near div power Partition Denom
-- statement:
--   The Dirichlet Transform construction uses the cont Diff Near div power Partition Denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L258-L272
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L258-L272

module
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.contDiffNear_div_powerPartitionDenom {n : ℕ} {f : (ι → ℝ) → ℂ}
    (hf : ContDiffNearStdSimplex n f) (M : ℕ) :
    ContDiffNearStdSimplex n (fun u => f u / powerPartitionDenom M u) := by sorry
