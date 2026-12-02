-- Prove2me | Theorems.hex_fa.hex_5f.Thm_UnitaryProducts_Separation_zero_or_sin_half_ne_zero
-- name    : UnitaryProducts.Separation.zero_or_sin_half_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:12:03.100701+00:00
-- url     : https://prove2.me/theorems/fa5fb83c-afda-5ec1-9b10-86b5eded2133
-- title:
--   Separation: zero or sin half ne zero
-- statement:
--   Nonresonance excludes the nonzero zeros of the half-angle sine.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeparatedFrameKernel.lean#L54-L60
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeparatedFrameKernel.lean#L54-L60

module
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ContDiff FourierTransform Manifold
open Complex MeasureTheory Set Filter Function
noncomputable section
open UnitaryProducts UnitaryProducts.Separation

theorem UnitaryProducts.Separation.zero_or_sin_half_ne_zero {x : ℝ}
    (hnr : ∀ n : ℤ, n ≠ 0 → x ≠ 2 * Real.pi * n) :
    x = 0 ∨ Real.sin (x / 2) ≠ 0 := by sorry
