-- Prove2me | Theorems.hex_e3.hex_15.Thm_DirichletTransform_carlsonSimplexCLM_tangent
-- name    : DirichletTransform.carlsonSimplexCLM_tangent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:34.797339+00:00
-- url     : https://prove2.me/theorems/e315e307-717c-5b30-81eb-3faf786e6ee0
-- title:
--   Dirichlet Transform: carlson Simplex CLM tangent
-- statement:
--   A coordinate tangent vector is sent to the difference of the corresponding nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L108-L110
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L108-L110

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonSimplexCLM_tangent (z : ι → ℂ) (i j : ι) :
    carlsonSimplexCLM z (Pi.single i 1 - Pi.single j 1) = z i - z j := by sorry
