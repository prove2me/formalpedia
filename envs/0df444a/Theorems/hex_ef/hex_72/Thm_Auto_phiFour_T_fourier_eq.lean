-- Prove2me | Theorems.hex_ef.hex_72.Thm_Auto_phiFour_T_fourier_eq
-- name    : Auto.phiFour_T_fourier_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:06:38.21358+00:00
-- url     : https://prove2.me/theorems/ef72461c-2bb7-5ca1-9139-fa4edf8dec83
-- title:
--   Auto: phi Four T fourier eq
-- statement:
--   The Fourier transform of `T phiFour`, with its translation phase explicit.
--   The paired form below removes this phase for the short-variation estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5351-L5458
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5351-L5458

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

theorem Auto.phiFour_T_fourier_eq (b : windowBasedBumpFunctions) (k : ℤ)
    (xi : ℝ) :
    FourierTransform.fourier
      (fun x : ℝ =>
        ((Auto.aux_T
          (fun y : ℝ => windowBasedBumpFunctions.phiFour b k y) x : ℝ) : ℂ)) xi =
      (Real.fourierChar (-(xi * (2 : ℝ) ^ (-k)))).1 *
        (2 * Real.pi * Complex.I * (xi : ℂ) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi -
          ((2 : ℝ) ^ k : ℂ) * (xi : ℂ) *
            iteratedDeriv 1 (FourierTransform.fourier
              (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) xi) := by sorry
