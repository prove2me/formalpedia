-- Prove2me | Theorems.hex_ef.hex_88.Thm_Auto_aux_thetaPrimitive_fourier_complex_const_mul
-- name    : Auto.aux_thetaPrimitive_fourier_complex_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:12:05.927819+00:00
-- url     : https://prove2.me/theorems/ef882386-6a7e-5499-babd-26c73a410164
-- title:
--   Auto: aux theta Primitive fourier complex const mul
-- statement:
--   The Auto construction uses the aux theta Primitive fourier complex const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4071-L4079
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4071-L4079

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_thetaPrimitive_fourier_complex_const_mul
    (c : ℂ) (f : ℝ → ℂ) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => c * f x) xi =
      c * FourierTransform.fourier f xi := by sorry
