-- Prove2me | Theorems.hex_fa.hex_1a.Thm_KKPSpectral_BN_mul_diagonal_mul_transpose_apply
-- name    : KKPSpectral.BN.mul_diagonal_mul_transpose_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:24.458162+00:00
-- url     : https://prove2.me/theorems/fa1a8c20-9c8d-5709-9fc3-a638a35e71b8
-- title:
--   BN: mul diagonal mul transpose apply
-- statement:
--   The BN construction uses the mul diagonal mul transpose apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L162-L169
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L162-L169

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}

theorem KKPSpectral.BN.mul_diagonal_mul_transpose_apply [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (d : n → ℝ) (a b : n) :
    (U * diagonal d * Uᵀ) a b = ∑ k, d k * U a k * U b k := by sorry

alias «BN».«mul_diagonal_mul_transpose_apply» := KKPSpectral.BN.mul_diagonal_mul_transpose_apply
