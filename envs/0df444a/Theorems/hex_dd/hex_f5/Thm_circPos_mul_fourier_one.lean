-- Prove2me | Theorems.hex_dd.hex_f5.Thm_circPos_mul_fourier_one
-- name    : circPos_mul_fourier_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:21.428344+00:00
-- url     : https://prove2.me/theorems/ddf59d22-07e5-537f-9d5a-521e1e7a8156
-- title:
--   circ Pos mul fourier one: circ Pos mul fourier one
-- statement:
--   The circ Pos mul fourier one construction uses the circ Pos mul fourier one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8925-L8937
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8925-L8937

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem circPos_mul_fourier_one (g : CircFun) :
    circPos (g * fourier 1) = shift (circPos g) + circCoeff 0 g • e0 := by sorry
