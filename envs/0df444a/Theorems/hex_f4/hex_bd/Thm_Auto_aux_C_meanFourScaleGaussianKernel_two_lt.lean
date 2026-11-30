-- Prove2me | Theorems.hex_f4.hex_bd.Thm_Auto_aux_C_meanFourScaleGaussianKernel_two_lt
-- name    : Auto.aux_C_meanFourScaleGaussianKernel_two_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:00.424822+00:00
-- url     : https://prove2.me/theorems/f4bde06e-846b-4234-bb50-1b16047d872b
-- title:
--   Auto: aux C mean Four Scale Gaussian Kernel two lt
-- statement:
--   The sharp finite-order mean four-scale Gaussian-kernel constant estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16535-L16537
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16535-L16537

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_C_meanFourScaleGaussianKernel_two_lt :
    C_meanFourScaleGaussianKernel 2 < (2 : ℝ) ^ 45 := by sorry
