-- Prove2me | Theorems.hex_f5.hex_98.Thm_Auto_aux_C_fourScaleGaussianKernel_bound
-- name    : Auto.aux_C_fourScaleGaussianKernel_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:20.210952+00:00
-- url     : https://prove2.me/theorems/f5984dfd-235f-4520-b699-1cef9aa7dab0
-- title:
--   Auto: aux C four Scale Gaussian Kernel bound
-- statement:
--   The general pass-8 bound for the four-scale Gaussian kernel constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15540-L15603
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15540-L15603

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

theorem Auto.aux_C_fourScaleGaussianKernel_bound (N : ℕ) :
    C_fourScaleGaussianKernel N ≤ (2 : ℝ) ^ (25 * (N + 1) ^ 3) := by sorry
