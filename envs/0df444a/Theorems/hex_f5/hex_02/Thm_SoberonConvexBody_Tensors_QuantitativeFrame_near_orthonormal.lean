-- Prove2me | Theorems.hex_f5.hex_02.Thm_SoberonConvexBody_Tensors_QuantitativeFrame_near_orthonormal
-- name    : SoberonConvexBody.Tensors.QuantitativeFrame.near_orthonormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:00.851199+00:00
-- url     : https://prove2.me/theorems/f502c982-4231-4a7f-a34b-a0a0d1bad1f9
-- title:
--   Quantitative Frame: near orthonormal
-- statement:
--   The Quantitative Frame construction uses the near orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/QuantitativeFrame.lean#L61-L177
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/QuantitativeFrame.lean#L61-L177

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame

theorem SoberonConvexBody.Tensors.QuantitativeFrame.near_orthonormal (delta : Real) (hd : 0 ≤ delta) (hsmall : delta < 1/100)
    (n : Fin 4 -> E4) (hn : forall i, norm (n i) = 1)
    (hp : forall i j, i ≠ j -> |inner Real (n i) (n j)| ≤ delta) :
    ∃ q : Fin 4 -> E4, IsONFrame q ∧ forall i, norm (n i - q i) ≤ 26*delta := by sorry
