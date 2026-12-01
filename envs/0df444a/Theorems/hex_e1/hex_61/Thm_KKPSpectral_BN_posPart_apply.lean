-- Prove2me | Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
-- name    : KKPSpectral.BN.posPart_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:23.776973+00:00
-- url     : https://prove2.me/theorems/e161b921-1c1a-5167-9a5a-8e449b54adc1
-- title:
--   BN: pos Part apply
-- statement:
--   The BN construction uses the pos Part apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L87-L89
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L87-L89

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

theorem KKPSpectral.BN.posPart_apply (X : Matrix m n ℝ) (i : m) (j : n) :
    posPart X i j = max (X i j) 0 := by sorry

alias «BN».«posPart_apply» := KKPSpectral.BN.posPart_apply

attribute [defeq] KKPSpectral.BN.posPart_apply
