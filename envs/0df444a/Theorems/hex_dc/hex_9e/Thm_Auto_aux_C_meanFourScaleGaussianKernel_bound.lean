-- Prove2me | Theorems.hex_dc.hex_9e.Thm_Auto_aux_C_meanFourScaleGaussianKernel_bound
-- name    : Auto.aux_C_meanFourScaleGaussianKernel_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:50.155642+00:00
-- url     : https://prove2.me/theorems/dc9ee974-b8bf-5d88-8359-380230ea8254
-- title:
--   Auto: aux C mean Four Scale Gaussian Kernel bound
-- statement:
--   The general explicit bound for the mean four-scale Gaussian-kernel constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16379-L16488
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16379-L16488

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

theorem Auto.aux_C_meanFourScaleGaussianKernel_bound (N : ℕ) :
    C_meanFourScaleGaussianKernel N ≤ (2 : ℝ) ^ (30 * (N + 1) ^ 3) := by sorry
