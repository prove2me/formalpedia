-- Prove2me | Theorems.hex_e7.hex_e5.Thm_SYK_MatrixAnalysis_normalizedSchattenNorm_opNorm_mul_le
-- name    : SYK.MatrixAnalysis.normalizedSchattenNorm_opNorm_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:21.878286+00:00
-- url     : https://prove2.me/theorems/e7e50062-aa33-5ea6-85ae-9c5e37369fcf
-- title:
--   Matrix Analysis: normalized Schatten Norm op Norm mul le
-- statement:
--   Left multiplication by a bounded operator.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L448-L459
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L448-L459

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.L2Operator
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

theorem SYK.MatrixAnalysis.normalizedSchattenNorm_opNorm_mul_le
    [Nonempty n]
    {p : ℝ} (hp : 1 ≤ p) (A B : Matrix n n 𝕜) :
    normalizedSchattenNorm p (A * B) ≤
      ‖A‖ * normalizedSchattenNorm p B := by sorry
